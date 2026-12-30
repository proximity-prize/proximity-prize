import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
set_option linter.all false
private def _sL (a k:Nat):Nat:=Nat.shiftLeft a k
private def _sR (a k:Nat):Nat:=Nat.shiftRight a k
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100
private def kY:=0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000
private def iZ:=0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f00000000
private def oJ:=0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff0000000000000000
private def rZ:=0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000
private def jY:=0xffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def oK:=0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
private def tY:=0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
private def yG:=0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
private def yH:=0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
section UnitGroupOfLocatorSpectrum6422
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower
namespace FastBF64
open Polynomial BinaryField BF64
private abbrev Mo:Nat:=0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private abbrev SW:Nat:=oU
private abbrev Sm:Nat:=(_sR oU 8)
private abbrev Sn:Nat:=kY
private abbrev Sq:Nat:=iZ
private abbrev Su:Nat:=(_sR kY 16)
private abbrev Sz:Nat:=oJ
private abbrev T2:Nat:=(_sR iZ 32)
private abbrev T4:Nat:=rZ
private abbrev T7:Nat:=(_sR oJ 64)
private abbrev Q1:Nat:=(KB (KB (KB (Qt rZ 112 768 0xffff) 528 0xffff) 256 0xffff) 16 0xffff)
private abbrev Q3:Nat:=(_sR rZ 128)
private abbrev Q4:Nat:=jY
private abbrev Q6:Nat:=(MH jY 544 0xffffffff 0 0xffffffff)
private abbrev Q7:Nat:=oK
private abbrev Q8:Nat:=(_sR oK 1)
private abbrev Q9:Nat:=tY
private abbrev QL:Nat:=(_sL tY 2)
private abbrev Qn:Nat:=yG
private abbrev Qv:Nat:=(_sR yG 4)
private abbrev RK:Nat:=(KB (KB (KB (Qt jY 176 336 0xffffffffffffff) 264 0xff) 136 0xff) 8 0xff)
private abbrev Rd:Nat:=(KB (KB (KB (Qt jY 184 328 0xffffffffffffff) 256 0xff) 128 0xff) 0 0xff)
private abbrev Re:Nat:=yH
private abbrev Rf:Nat:=(_sR yH 16)
def DET (x:Nat):Nat:=
  let x:=(x &&& 0xFFFFFFFF) ||| ((x>>>32)<<<256)
  let x:=(x &&& Rf) ||| ((x &&& Re)<<<112)
  let x:=(x &&& Rd) ||| ((x &&& RK)<<<56)
  let x:=(x &&& Qv) ||| ((x &&& Qn)<<<28)
  let x:=(x &&& Q9) ||| ((x &&& QL)<<<14)
  (x &&& Q8) ||| ((x &&& Q7)<<<7)
def FDt (x:Nat):Nat:=
  let x:=x &&& Mo
  let x:=(x &&& Sm) ||| ((x &&& SW)>>>7)
  let x:=(x &&& Su) ||| ((x &&& Sn)>>>14)
  let x:=(x &&& T2) ||| ((x &&& Sq)>>>28)
  let x:=(x &&& T7) ||| ((x &&& Sz)>>>56)
  let x:=(x &&& Q3) ||| ((x &&& T4)>>>112)
  let x:=(x &&& Q6) ||| ((x &&& Q1)>>>224)
  (x &&& 0xffffffffffffffff) ||| ((x &&& Q4)>>>448)
def EHP (p:Nat):Nat:=
  let h:=p>>>64
  let l:=p &&& 0xFFFFFFFFFFFFFFFF
  l ^^^ h ^^^ (h<<<1) ^^^ (h<<<3) ^^^ (h<<<4)
def LIb (a b:Nat):Nat:=
  let p:=FDt (DET a*DET b)
  EHP (EHP p)
def Bo4 (a b:BF64):BF64:=
  BF64.ofBitVec (BitVec.ofNat 64 (LIb a.toBitVec.toNat b.toBitVec.toNat))
private def MT (m:Nat) (p:Nat ->Bool):Nat ->Bool
  | 0=>true
  | n+1=>(m.testBit n==p n) && MT m p n
private theorem T9 (m:Nat) (p:Nat ->Bool):
    ∀ n,MT m p n=true ->∀ i<n,m.testBit i=p i
  | 0,_,_,hi=>absurd hi (Nat.not_lt_zero _)
  | n+1,h,i,hi=>by
    simp only [MT,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he:i=n
    . exact he ▸ h.1
    . exact T9 m p n h.2 i (by omega)
private theorem K2 (m N:Nat) (p:Nat ->Bool)
    (hlt:m<2 ^ N) (hf:MT m p N=true)
    (hge:∀ i,N<=i ->p i=false) (i:Nat):
    m.testBit i=p i:=by
  by_cases hi:i<N
  . exact T9 m p N hf i hi
  . rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
        hge i (by omega)]
private theorem Ue (n k:Nat) (h:∀ j,k<=j ->n.testBit j=false):
    n<2 ^ k:=by
  have hz:n/2 ^ k=0:=by
    apply Nat.eq_of_testBit_eq;intro j
    have hd:n/2 ^ k=n>>>k:=(Nat.shiftRight_eq_div_pow n k).symm
    rw [hd,Nat.testBit_shiftRight,Nat.zero_testBit]
    exact h (k+j) (by omega)
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hz
private theorem Wf (i:Nat):(Rf).testBit i=(decide (i<512) && decide (i % 256<16)):=
  K2 Rf 512 (fun j=>decide (j<512) && decide (j % 256<16)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Wd (i:Nat):(Re).testBit i=(decide (i<512) && decide (16<=i % 256/\ i % 256<32)):=
  K2 Re 512 (fun j=>decide (j<512) && decide (16<=j % 256/\ j % 256<32)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Z5 (i:Nat):(Rd).testBit i=(decide (i<512) && decide (i % 128<8)):=
  K2 Rd 512 (fun j=>decide (j<512) && decide (j % 128<8)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Z3 (i:Nat):(RK).testBit i=(decide (i<512) && decide (8<=i % 128/\ i % 128<16)):=
  K2 RK 512 (fun j=>decide (j<512) && decide (8<=j % 128/\ j % 128<16)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Z2 (i:Nat):(Qv).testBit i=(decide (i<512) && decide (i % 64<4)):=
  K2 Qv 512 (fun j=>decide (j<512) && decide (j % 64<4)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Yz (i:Nat):(Qn).testBit i=(decide (i<512) && decide (4<=i % 64/\ i % 64<8)):=
  K2 Qn 512 (fun j=>decide (j<512) && decide (4<=j % 64/\ j % 64<8)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Yt (i:Nat):(Q9).testBit i=(decide (i<512) && decide (i % 32<2)):=
  K2 Q9 512 (fun j=>decide (j<512) && decide (j % 32<2)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Yn (i:Nat):(QL).testBit i=(decide (i<512) && decide (2<=i % 32/\ i % 32<4)):=
  K2 QL 512 (fun j=>decide (j<512) && decide (2<=j % 32/\ j % 32<4)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem Yd (i:Nat):(Q8).testBit i=(decide (i<512) && decide (i % 16<1)):=
  K2 Q8 512 (fun j=>decide (j<512) && decide (j % 16<1)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem YZ (i:Nat):(Q7).testBit i=(decide (i<512) && decide (1<=i % 16/\ i % 16<2)):=
  K2 Q7 512 (fun j=>decide (j<512) && decide (1<=j % 16/\ j % 16<2)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<512 by omega]) i
private theorem ft (i:Nat):(0xFFFFFFFF:Nat).testBit i=decide (i<32):=
  K2 0xFFFFFFFF 32 (fun j=>decide (j<32)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<32 by omega]) i
private theorem i2 (i:Nat):(Mo).testBit i=(decide (i<1024) && decide (i % 8<1)):=
  K2 Mo 1024 (fun j=>decide (j<1024) && decide (j % 8<1)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem ZH (i:Nat):(Sm).testBit i=(decide (i<1024) && decide (i % 16<1)):=
  K2 Sm 1024 (fun j=>decide (j<1024) && decide (j % 16<1)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem ZB (i:Nat):(SW).testBit i=(decide (i<1024) && decide (8<=i % 16/\ i % 16<9)):=
  K2 SW 1024 (fun j=>decide (j<1024) && decide (8<=j % 16/\ j % 16<9)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Zh (i:Nat):(Su).testBit i=(decide (i<1024) && decide (i % 32<2)):=
  K2 Su 1024 (fun j=>decide (j<1024) && decide (j % 32<2)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem ZT (i:Nat):(Sn).testBit i=(decide (i<1024) && decide (16<=i % 32/\ i % 32<18)):=
  K2 Sn 1024 (fun j=>decide (j<1024) && decide (16<=j % 32/\ j % 32<18)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Zn (i:Nat):(T2).testBit i=(decide (i<1024) && decide (i % 64<4)):=
  K2 T2 1024 (fun j=>decide (j<1024) && decide (j % 64<4)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Zk (i:Nat):(Sq).testBit i=(decide (i<1024) && decide (32<=i % 64/\ i % 64<36)):=
  K2 Sq 1024 (fun j=>decide (j<1024) && decide (32<=j % 64/\ j % 64<36)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Zp (i:Nat):(T7).testBit i=(decide (i<1024) && decide (i % 128<8)):=
  K2 T7 1024 (fun j=>decide (j<1024) && decide (j % 128<8)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Zo (i:Nat):(Sz).testBit i=(decide (i<1024) && decide (64<=i % 128/\ i % 128<72)):=
  K2 Sz 1024 (fun j=>decide (j<1024) && decide (64<=j % 128/\ j % 128<72)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Wl (i:Nat):(Q3).testBit i=(decide (i<1024) && decide (i % 256<16)):=
  K2 Q3 1024 (fun j=>decide (j<1024) && decide (j % 256<16)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Wg (i:Nat):(T4).testBit i=(decide (i<1024) && decide (128<=i % 256/\ i % 256<144)):=
  K2 T4 1024 (fun j=>decide (j<1024) && decide (128<=j % 256/\ j % 256<144)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem XX (i:Nat):(Q6).testBit i=(decide (i<1024) && decide (i % 512<32)):=
  K2 Q6 1024 (fun j=>decide (j<1024) && decide (j % 512<32)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem X3 (i:Nat):(Q1).testBit i=(decide (i<1024) && decide (256<=i % 512/\ i % 512<288)):=
  K2 Q1 1024 (fun j=>decide (j<1024) && decide (256<=j % 512/\ j % 512<288)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Xf (i:Nat):(0xffffffffffffffff).testBit i=(decide (i<1024) && decide (i % 1024<64)):=
  K2 0xffffffffffffffff 1024 (fun j=>decide (j<1024) && decide (j % 1024<64)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem Xb (i:Nat):(Q4).testBit i=(decide (i<1024) && decide (512<=i % 1024/\ i % 1024<576)):=
  K2 Q4 1024 (fun j=>decide (j<1024) && decide (512<=j % 1024/\ j % 1024<576)) (by decide+kernel) (by decide+kernel) (by intro j hj;simp [show ¬ j<1024 by omega]) i
private theorem sp0 (x i:Nat) (hx:x<2 ^ 64):
    (((x &&& 0xFFFFFFFF) ||| ((x>>>32)<<<256))).testBit i=
      (decide (i<512/\ i % 256<32) && x.testBit (i % 256+32*(i/256))):=by
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ft]
  by_cases h1:i<32
  . have h2:¬ 256<=i:=by omega
    have hm:i<512/\ i % 256<32:=by omega
    have heq:i=i % 256+32*(i/256):=by omega
    simp [h1,h2,hm, <-heq]
  . by_cases h2:256<=i/\ i<288
    . have hm:i<512/\ i % 256<32:=by omega
      have heq:32+(i -256)=i % 256+32*(i/256):=by omega
      simp [h1,h2.1,hm,heq]
    . have hnot:¬ (i<512/\ i % 256<32):=by omega
      simp [h1,hnot]
      intro hge
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
private theorem Te (i W:Nat) (hw:0<W):
    i/(8*W)=2*(i/(16*W))+(i % (16*W))/(8*W):=by
  have h1:i=(8*W)*(2*(i/(16*W)))+i % (16*W):=by
    have:=Nat.div_add_mod i (16*W);linarith
  conv_lhs=>rw [h1]
  rw [Nat.mul_add_div (by omega:0<8*W)]
private theorem TT (i W:Nat) (hw:0<W) (hge:7*W<=i) (hr:i % (16*W)<7*W):
    (i -7*W) % (16*W)=i % (16*W)+9*W:=by
  have hdm:=Nat.div_add_mod i (16*W)
  have Zz:16*W<=i:=by
    by_contra hlt;push Not at hlt
    rw [Nat.mod_eq_of_lt hlt] at hr;omega
  have Fr9:1<=i/(16*W):=Nat.div_pos Zz (by omega)
  have Ahi:i -7*W=16*W*(i/(16*W) -1)+(i % (16*W)+9*W):=by
    have A96:16*W*(i/(16*W) -1)+16*W=16*W*(i/(16*W)):=by
      rw [<-Nat.mul_add_one,Nat.sub_add_cancel Fr9]
    omega
  rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
private theorem TR (i W:Nat) (hw:0<W) (hr:7*W<=i % (16*W)):
    (i -7*W) % (16*W)=i % (16*W) -7*W:=by
  have hdm:=Nat.div_add_mod i (16*W)
  have Q0:=Nat.mod_lt i (show 0<16*W by omega)
  have Ahi:i -7*W=16*W*(i/(16*W))+(i % (16*W) -7*W):=by omega
  rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
private theorem Uh (i W:Nat) (hw:0<W) (hr:7*W<=i % (16*W)):
    (i -7*W)/(16*W)=i/(16*W):=by
  have hdm:=Nat.div_add_mod i (16*W)
  have Q0:=Nat.mod_lt i (show 0<16*W by omega)
  have Ahi:i -7*W=16*W*(i/(16*W))+(i % (16*W) -7*W):=by omega
  conv_lhs=>rw [Ahi]
  have hz:(i % (16*W) -7*W)/(16*W)=0:=Nat.div_eq_of_lt (by omega)
  rw [Nat.mul_add_div (by omega:0<16*W),hz,Nat.add_zero]
private theorem LC (f:Nat ->Bool) (x mlo mhi:Nat) (P W SH:Nat)
    (hP:P=16*W) (SS:SH=7*W) (hdiv:512 % P=0) (hw:0<W)
    (Py:∀ i,mlo.testBit i=(decide (i<512) && decide (i % P<W)))
    (Pq:∀ i,mhi.testBit i=(decide (i<512) && decide (W<=i % P/\ i % P<2*W)))
    (hx:∀ i,x.testBit i=(decide (i<512/\ i % P<2*W) && f (i % P+2*W*(i/P)))):
    ∀ i,((x &&& mlo) ||| ((x &&& mhi)<<<SH)).testBit i=
      (decide (i<512/\ i % (8*W)<W) && f (i % (8*W)+W*(i/(8*W)))):=by
  subst hP;subst SS
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Py,Pq,hx]
  by_cases hi:i<512
  . have hq:=Te i W hw
    have Lx:i % (8*W)=(i % (16*W)) % (8*W):=by
      rw [show 16*W=8*W*2 by ring,Nat.mod_mul_right_mod]
    by_cases c1:i % (16*W)<W
    . have i5:i % (16*W)<2*W:=by omega
      have cm:i % (8*W)=i % (16*W):=by rw [Lx,Nat.mod_eq_of_lt (by omega)]
      have cd:(i % (16*W))/(8*W)=0:=Nat.div_eq_of_lt (by omega)
      have K4:i % (16*W)+2*W*(i/(16*W))=i % (8*W)+W*(i/(8*W)):=by
        rw [cm,hq,cd];ring
      have Il1:(decide (7*W<=i) && ((decide (i -7*W<512/\ (i -7*W) % (16*W)<2*W) &&
          f ((i -7*W) % (16*W)+2*W*((i -7*W)/(16*W)))) &&
          (decide (i -7*W<512) && decide (W<=(i -7*W) % (16*W)/\ (i -7*W) % (16*W)<2*W))))=false:=by
        by_cases hge:7*W<=i
        . have hm:=TT i W hw hge (by omega)
          simp [hge,hm,show ¬ (i % (16*W)+9*W<2*W) by omega]
        . simp [hge]
      rw [Il1,Bool.or_false]
      simp [hi,c1,i5,cm,K4]
    . by_cases c2:8*W<=i % (16*W)/\ i % (16*W)<9*W
      . have cm:i % (8*W)=i % (16*W) -8*W:=by
          rw [Lx]
          have:i % (16*W)=8*W*1+(i % (16*W) -8*W):=by omega
          conv_lhs=>rw [this]
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have cd:(i % (16*W))/(8*W)=1:=by
          have:i % (16*W)=8*W*1+(i % (16*W) -8*W):=by omega
          conv_lhs=>rw [this]
          rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
        have hge:7*W<=i:=by have:=Nat.div_add_mod i (16*W);omega
        have Cle:i -7*W<512:=by omega
        have hm:=TR i W hw (by omega)
        have hd:=Uh i W hw (by omega)
        have K4:(i % (16*W) -7*W)+2*W*(i/(16*W))=i % (8*W)+W*(i/(8*W)):=by
          rw [cm,hq,cd]
          have hmul:2*W*(i/(16*W))=W*(2*(i/(16*W))):=by ring
          have Fr7:W*(2*(i/(16*W))+1)=W*(2*(i/(16*W)))+W:=by ring
          omega
        simp [hi,c1,hge,Cle,hm,hd,K4,show W<=i % (16*W) -7*W/\ i % (16*W) -7*W<2*W by omega,
              show i % (8*W)<W by omega]
      . have U7:¬ (i % (8*W)<W):=by
          rw [Lx]
          have Q0:=Nat.mod_lt i (show 0<16*W by omega)
          by_cases Po:i % (16*W)<8*W
          . rw [Nat.mod_eq_of_lt Po];omega
          . have:i % (16*W)=8*W*1+(i % (16*W) -8*W):=by omega
            rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)];omega
        have Ar4:∀ hge:7*W<=i,¬ (W<=(i -7*W) % (16*W)/\ (i -7*W) % (16*W)<2*W):=by
          intro hge ⟨hlo,hhi⟩
          by_cases h7:7*W<=i % (16*W)
          . rw [TR i W hw h7] at hlo hhi;omega
          . rw [TT i W hw hge (by omega)] at hlo hhi;omega
        by_cases hge:7*W<=i
        . simp [hi,c1,U7,hge,Ar4 hge]
        . simp [hi,c1,U7,hge]
  . have Ar4:∀ hge:7*W<=i,i -7*W<512 ->¬ (W<=(i -7*W) % (16*W)/\ (i -7*W) % (16*W)<2*W):=by
      intro hge Cle ⟨hlo,hhi⟩
      have mB:512=16*W*(512/(16*W)):=by have:=Nat.div_add_mod 512 (16*W);omega
      have YY:16*W<=512:=by
        by_contra hlt;push Not at hlt
        rw [Nat.mod_eq_of_lt hlt] at hdiv;omega
      have Fr9:1<=512/(16*W):=Nat.div_pos YY (by omega)
      have Ahi:i -7*W=16*W*(512/(16*W) -1)+(9*W+(i -512)):=by
        have A96:16*W*(512/(16*W) -1)+16*W=16*W*(512/(16*W)):=by
          rw [<-Nat.mul_add_one,Nat.sub_add_cancel Fr9]
        omega
      rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hhi
      omega
    by_cases hge:7*W<=i
    . by_cases Cle:i -7*W<512
      . simp [hi,hge,Cle,Ar4 hge Cle]
      . simp [hi,hge,Cle]
    . simp [hi,hge]
theorem OKd (x:Nat) (hx:x<2 ^ 64) (i:Nat):
    (DET x).testBit i=(decide (i<512/\ i % 8=0) && x.testBit (i/8)):=by
  unfold DET
  have h0:=fun j=>sp0 x j hx
  have h1:=LC (fun k=>x.testBit k) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) Wf Wd h0
  have h2:=LC (fun k=>x.testBit k) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) Z5 Z3 h1
  have h3:=LC (fun k=>x.testBit k) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) Z2 Yz h2
  have h4:=LC (fun k=>x.testBit k) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) Yt Yn h3
  have h5:=LC (fun k=>x.testBit k) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) Yd YZ h4 i
  rw [h5]
  by_cases hc:i<512/\ i % 8=0
  . have hlt:i<512/\ i % 8<1:=⟨hc.1,by omega⟩
    have K4:i % 8+1*(i/8)=i/8:=by omega
    simp [hc,hlt,K4]
  . have hlt:¬ (i<512/\ i % 8<1):=by omega
    simp [hc,hlt]
private theorem K6 (f:Nat ->Bool) (x mlo mhi:Nat) (P W SH:Nat)
    (hP:P=16*W) (SS:SH=7*W) (hdiv:1024 % P=0) (hw:0<W)
    (Py:∀ i,mlo.testBit i=(decide (i<1024) && decide (i % P<W)))
    (Pq:∀ i,mhi.testBit i=(decide (i<1024) && decide (8*W<=i % P/\ i % P<9*W)))
    (hx:∀ i,x.testBit i=(decide (i<1024/\ i % (8*W)<W) && f (i % (8*W)+W*(i/(8*W))))):
    ∀ i,((x &&& mlo) ||| ((x &&& mhi)>>>SH)).testBit i=
      (decide (i<1024/\ i % P<2*W) && f (i % P+2*W*(i/P))):=by
  subst hP;subst SS
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Py,Pq,hx]
  by_cases hi:i<1024
  . have hq:=Te i W hw
    have Lx:i % (8*W)=(i % (16*W)) % (8*W):=by
      rw [show 16*W=8*W*2 by ring,Nat.mod_mul_right_mod]
    by_cases c1:i % (16*W)<W
    . have cm:i % (8*W)=i % (16*W):=by rw [Lx,Nat.mod_eq_of_lt (by omega)]
      have cd:(i % (16*W))/(8*W)=0:=Nat.div_eq_of_lt (by omega)
      have N5:(7*W+i) % (16*W)=i % (16*W)+7*W:=by
        have hdm:=Nat.div_add_mod i (16*W)
        have Ahi:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
        rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
      simp [hi,c1,cm,hq,cd,N5,show i % (16*W)<2*W by omega,
            show ¬ (8*W<=i % (16*W)+7*W) by omega,
            show i % (16*W)+W*(2*(i/(16*W)))=i % (16*W)+2*W*(i/(16*W)) by ring]
    . by_cases c2:i % (16*W)<2*W
      . have Cle:7*W+i<1024:=by
          have hdm:=Nat.div_add_mod i (16*W)
          have m9:1024=16*W*(1024/(16*W)):=by have:=Nat.div_add_mod 1024 (16*W);omega
          have i6:i/(16*W)<1024/(16*W):=Nat.div_lt_of_lt_mul (by omega)
          have hle:=Nat.mul_le_mul_left (16*W) (Nat.succ_le_of_lt i6)
          rw [Nat.mul_add_one] at hle;omega
        have hdm:=Nat.div_add_mod i (16*W)
        have N5:(7*W+i) % (16*W)=i % (16*W)+7*W:=by
          have Ahi:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
          rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have UE:7*W+i=8*W*(2*(i/(16*W))+1)+(i % (16*W) -W):=by
          have h1:16*W*(i/(16*W))=8*W*(2*(i/(16*W))):=by ring
          have h2:8*W*(2*(i/(16*W))+1)=8*W*(2*(i/(16*W)))+8*W:=by ring
          omega
        have V2:(7*W+i) % (8*W)=i % (16*W) -W:=by
          rw [UE,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        have V1:(7*W+i)/(8*W)=2*(i/(16*W))+1:=by
          conv_lhs=>rw [UE]
          have hz:(i % (16*W) -W)/(8*W)=0:=Nat.div_eq_of_lt (by omega)
          rw [Nat.mul_add_div (by omega:0<8*W),hz,Nat.add_zero]
        have K4:(i % (16*W) -W)+W*(2*(i/(16*W))+1)=i % (16*W)+2*W*(i/(16*W)):=by
          have hmul:W*(2*(i/(16*W))+1)=2*W*(i/(16*W))+W:=by ring
          omega
        simp [hi,c1,c2,Cle,N5,V2,V1,K4,
              show i % (16*W) -W<W by omega,
              show 8*W<=i % (16*W)+7*W/\ i % (16*W)+7*W<9*W by omega]
      . have Ar4:¬ (8*W<=(7*W+i) % (16*W)/\ (7*W+i) % (16*W)<9*W):=by
          rintro ⟨hlo,hhi⟩
          have hdm:=Nat.div_add_mod i (16*W)
          have Q0:=Nat.mod_lt i (show 0<16*W by omega)
          by_cases h9:i % (16*W)<9*W
          . have Ahi:7*W+i=16*W*(i/(16*W))+(i % (16*W)+7*W):=by omega
            have hm:(7*W+i) % (16*W)=i % (16*W)+7*W:=by rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
            omega
          . have Ahi:7*W+i=16*W*(i/(16*W)+1)+(i % (16*W) -9*W):=by
              have A96:16*W*(i/(16*W)+1)=16*W*(i/(16*W))+16*W:=by ring
              omega
            have hm:(7*W+i) % (16*W)=i % (16*W) -9*W:=by rw [Ahi,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
            omega
        simp [hi,c1,c2,Ar4]
  . simp [hi,show ¬ (7*W+i<1024) by omega]
theorem LD7 (x:Nat) (i:Nat):
    (FDt x).testBit i=(decide (i<128) && x.testBit (8*i)):=by
  unfold FDt
  have h0:∀ j,(x &&& Mo).testBit j=
      (decide (j<1024/\ j % 8<1) && (fun k=>x.testBit (8*k)) (j % 8+1*(j/8))):=by
    intro j
    simp only [Nat.testBit_and,i2]
    by_cases hj:j<1024/\ j % 8<1
    . have hm:j % 8=0:=by omega
      have heq:8*(j/8)=j:=by omega
      simp [hj.1,hj.2,hm,heq]
    . by_cases h1:j<1024
      . have h2:¬ j % 8<1:=by omega
        simp [h1,h2]
      . simp [h1]
  have h1:=K6 (fun k=>x.testBit (8*k)) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) ZH ZB h0
  have h2:=K6 (fun k=>x.testBit (8*k)) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) Zh ZT h1
  have h3:=K6 (fun k=>x.testBit (8*k)) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) Zn Zk h2
  have h4:=K6 (fun k=>x.testBit (8*k)) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) Zp Zo h3
  have h5:=K6 (fun k=>x.testBit (8*k)) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) Wl Wg h4
  have h6:=K6 (fun k=>x.testBit (8*k)) _ _ _ 512 32 224 rfl rfl (by decide) (by omega) XX X3 h5
  have h7:=K6 (fun k=>x.testBit (8*k)) _ _ _ 1024 64 448 rfl rfl (by decide) (by omega) Xf Xb h6 i
  rw [h7]
  by_cases hi:i<128
  . have CjJ:i<1024/\ i % 1024<128:=⟨by omega,by omega⟩
    have K4:i % 1024+128*(i/1024)=i:=by omega
    simp [hi,CjJ,K4]
  . have CjJ:¬ (i<1024/\ i % 1024<128):=by omega
    simp [hi,CjJ]
private theorem Ug (m:Nat) (c:Nat ->Nat) (hc:∀ i<m,c i<256):
    (∑ i∈Finset.range m,c i*256 ^ i)<256 ^ m:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Finset.sum_range_succ]
    have h1:=ih (fun i hi=>hc i (by omega))
    have h2:c m<=255:=Nat.lt_succ_iff.mp (hc m (by omega))
    calc (∑ i∈Finset.range m,c i*256 ^ i)+c m*256 ^ m
        <256 ^ m+c m*256 ^ m:=Nat.add_lt_add_right h1 _
      _<=256 ^ m+255*256 ^ m:=Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
      _=256 ^ (m+1):=by ring
private theorem T8 (m:Nat) (c:Nat ->Nat) (hc:∀ i<m,c i<256) (k:Nat):
    (∑ i∈Finset.range m,c i*256 ^ i).testBit k=
      (decide (k/8<m) && (c (k/8)).testBit (k % 8)):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Finset.sum_range_succ]
    have hlt:=Ug m c (fun i hi=>hc i (by omega))
    have BUH:(256:Nat) ^ m=2 ^ (8*m):=by rw [show (256:Nat)=2 ^ 8 by rfl, <-pow_mul]
    rw [BUH] at hlt ⊢
    rw [Nat.add_comm,Nat.mul_comm (c m),Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hk:k/8<m
    . have Po:k<8*m:=by omega
      simp [hk,Po,show k/8<m+1 by omega,ih (fun i hi=>hc i (by omega))]
    . have Ua:¬ k<8*m:=by omega
      by_cases heq:k/8=m
      . have AQ2:k -8*m=k % 8:=by omega
        simp [Ua,heq,AQ2]
      . have hgt:8<=k -8*m:=by omega
        have m8:c m<2 ^ 8:=hc m (by omega)
        simp [Ua,show ¬ (k/8<m+1) by omega]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le m8 (Nat.pow_le_pow_right (by omega) hgt))
private theorem TH (x:Nat) (hx:x<2 ^ 64):
    DET x=∑ i∈Finset.range 64,(if x.testBit i then 1 else 0)*256 ^ i:=by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [OKd x hx k,
      T8 64 (fun i=>if x.testBit i then 1 else 0) (fun i _=>by split_ifs<;>omega) k]
  by_cases hk:k<512
  . have hq:k/8<64:=by omega
    by_cases hm:k % 8=0
    . simp [hk,hq,hm]
      cases x.testBit (k/8)<;>decide
    . simp [hk,hq,hm]
      split_ifs
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 1<2 ^ 1 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
      . simp
  . have hq:¬ (k/8<64):=by omega
    simp [hk,hq]
private def K3 (a b:Nat) (k:Nat):Nat:=
  ∑ i∈Finset.range 64,if i<=k/\ k -i<64/\ a.testBit i/\ b.testBit (k -i) then 1 else 0
private theorem Us (a b k:Nat):K3 a b k<256:=by
  unfold K3
  calc (∑ i∈Finset.range 64,if i<=k/\ k -i<64/\ a.testBit i/\ b.testBit (k -i) then 1 else 0)
      <=∑ _i∈Finset.range 64,1:=Finset.sum_le_sum (fun _ _=>by split_ifs<;>omega)
    _=64:=by simp
    _<256:=by omega
private theorem Un (a b:Nat) (ha:a<2 ^ 64) (hb:b<2 ^ 64):
    DET a*DET b=∑ k∈Finset.range 128,K3 a b k*256 ^ k:=by
  rw [TH a ha,TH b hb,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have Axc:∀ i j,((if a.testBit i then 1 else 0)*256 ^ i)*((if b.testBit j then 1 else 0)*256 ^ j)=
      (if a.testBit i/\ b.testBit j then 1 else 0)*256 ^ (i+j):=by
    intro i j
    cases ha1:a.testBit i<;>cases hb1:b.testBit j<;>simp [pow_add]<;>ring
  simp_rw [Axc]
  symm
  unfold K3
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [Finset.mem_range] at hi
  have FRo:∀ k,(if i<=k/\ k -i<64/\ a.testBit i/\ b.testBit (k -i) then 1 else 0)*256 ^ k=
      if i<=k/\ k -i<64/\ a.testBit i/\ b.testBit (k -i) then 256 ^ k else 0:=fun k=>by split_ifs<;>simp
  simp_rw [FRo]
  rw [<-Finset.sum_filter]
  have IuI:(Finset.range 128).filter (fun k=>i<=k/\ k -i<64/\ a.testBit i/\ b.testBit (k -i))=
      ((Finset.range 64).filter (fun j=>a.testBit i/\ b.testBit j)).map (addLeftEmbedding i):=by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_map,addLeftEmbedding_apply]
    constructor
    . rintro ⟨_,hle,hlt,ha1,hb1⟩
      exact ⟨k -i,⟨hlt,ha1,hb1⟩,by omega⟩
    . rintro ⟨j,⟨hj,ha1,hb1⟩,hkj⟩
      subst hkj
      exact ⟨by omega,by omega,by omega,ha1,by simpa [Nat.add_sub_cancel_left] using hb1⟩
  rw [IuI,Finset.sum_map]
  simp only [addLeftEmbedding_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _=>?_
  by_cases hc:a.testBit i=true/\ b.testBit j=true<;>simp [hc]
private theorem Uj (n:Nat):
    (n:ZMod 2)=if n % 2=1 then 1 else 0:=by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  . simp only [h0,show ¬ (0=1) by omega,ite_false]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
  . have BHC:(n:ZMod 2)=((n % 2:Nat):ZMod 2):=by
      conv_lhs=>rw [<-Nat.div_add_mod n 2]
      push_cast;simp [show (2:ZMod 2)=0 by decide]
    simp only [h1,ite_true,BHC,Nat.cast_one]
private theorem Ul (a b:BitVec 64) (k:Nat) (hk:k<128):
    ((K3 a.toNat b.toNat k:Nat):ZMod 2)=(toPoly a*toPoly b).coeff k:=by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(toPoly a).coeff i*(toPoly b).coeff j) k]
  unfold K3
  rw [Nat.cast_sum]
  have h64:∀ i,(toPoly a).coeff i*(toPoly b).coeff (k -i)=
      if i<64/\ k -i<64/\ a.toNat.testBit i/\ b.toNat.testBit (k -i) then (1:ZMod 2) else 0:=by
    intro i
    rw [toPoly_coeff,toPoly_coeff]
    by_cases h1:i<64<;>by_cases h2:k -i<64
    . simp only [h1,h2,dite_true,true_and,BitVec.getLsb_eq_getElem,Fin.getElem_fin,BitVec.getElem_eq_testBit_toNat]
      by_cases ha1:a.toNat.testBit i=true<;>by_cases hb1:b.toNat.testBit (k -i)=true<;>simp [ha1,hb1]
    . simp [h1,h2]
    . simp [h1,h2]
    . simp [h1,h2]
  simp_rw [h64]
  trans (∑ i∈Finset.range 128,if i<=k/\ i<64/\ k -i<64/\ a.toNat.testBit i/\ b.toNat.testBit (k -i) then (1:ZMod 2) else 0)
  . rw [<-Finset.sum_subset (Finset.range_mono (show 64<=128 by omega))]
    . refine Finset.sum_congr rfl fun i hi=>?_
      rw [Finset.mem_range] at hi
      by_cases hle:i<=k<;>by_cases hlt:k -i<64<;>by_cases ha1:a.toNat.testBit i<;>by_cases hb1:b.toNat.testBit (k -i)<;>
        simp [hi,hle,hlt,ha1,hb1]
    . intro i _ hni
      rw [Finset.mem_range] at hni
      simp [hni]
  . symm
    rw [<-Finset.sum_subset (Finset.range_mono (show k+1<=128 by omega))]
    . refine Finset.sum_congr rfl fun i hi=>?_
      rw [Finset.mem_range] at hi
      simp [show i<=k by omega]
    . intro i _ hni
      rw [Finset.mem_range] at hni
      simp [show ¬ i<=k by omega]
private theorem Uk (a b:BitVec 64):
    BitVec.ofNat 128 (FDt (DET a.toNat*DET b.toNat))=carryLessMul (w:=128) a b:=by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have h1:(BitVec.ofNat 128 (FDt (DET a.toNat*DET b.toNat)))[k]=
      (FDt (DET a.toNat*DET b.toNat)).testBit k:=by
    rw [BitVec.getElem_eq_testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow]
    simp only [hk,decide_true,Bool.true_and]
  rw [h1,LD7,Un a.toNat b.toNat a.isLt b.isLt,
      T8 128 (K3 a.toNat b.toNat) (fun i _=>Us _ _ i) (8*k)]
  have hdiv:8*k/8=k:=by omega
  have Axs:8*k % 8=0:=by omega
  simp only [hk,decide_true,Bool.true_and,hdiv,Axs,Nat.testBit_zero]
  have ByL:=congrArg (fun P=>P.coeff k) (toPoly_carryLessMul (w:=128) a b (by omega))
  rw [toPoly_coeff, <-Ul a b k hk,Uj] at ByL
  simp only [hk,dite_true,BitVec.getLsb_eq_getElem] at ByL
  have L9:(if (carryLessMul (w:=128) a b)[k]=true then (1:ZMod 2) else 0)=
      (if K3 a.toNat b.toNat k % 2=1 then 1 else 0):=ByL
  by_cases hbx:(carryLessMul (w:=128) a b)[k]=true
  . rw [if_pos hbx] at L9
    rcases Nat.mod_two_eq_zero_or_one (K3 a.toNat b.toNat k) with hm | hm
    . rw [hm,if_neg (by omega)] at L9;exact absurd L9 (by decide)
    . rw [hbx,hm];decide
  . have lz:(carryLessMul (w:=128) a b)[k]=false:=Bool.eq_false_iff.mpr hbx
    rw [if_neg hbx] at L9
    rcases Nat.mod_two_eq_zero_or_one (K3 a.toNat b.toNat k) with hm | hm
    . rw [lz,hm];decide
    . rw [hm,if_pos rfl] at L9;exact absurd L9 (by decide)
private theorem Up (h:BitVec 64):
    carryLessMul (w:=128) h reductionConstant=
      zeroExtendTo h ^^^ (zeroExtendTo h<<<1) ^^^ (zeroExtendTo h<<<3) ^^^ (zeroExtendTo h<<<4):=by
  have Uv:toPoly (carryLessMul (w:=128) h reductionConstant)=
      toPoly (zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h<<<1) ^^^ (zeroExtendTo h<<<3) ^^^ (zeroExtendTo h<<<4)):=by
    rw [toPoly_carryLessMul h reductionConstant (by omega),toPoly_reductionConstant,baseTail_eq]
    have hlt:(zeroExtendTo (w:=128) h).toNat<2 ^ 64:=by rw [toNat_zeroExtendTo h (by omega)];exact h.isLt
    simp only [toPoly_xor]
    rw [toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) hlt (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) hlt (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w:=128) h) hlt (by omega),
        toPoly_zeroExtendTo h (by omega)]
    ring
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hc:=congrArg (fun P=>P.coeff k) Uv
  rw [toPoly_coeff,toPoly_coeff] at hc
  simp only [hk,dite_true,BitVec.getLsb_eq_getElem] at hc
  have hc':(if (carryLessMul (w:=128) h reductionConstant)[k]=true then (1:ZMod 2) else 0)=
      (if (zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h<<<1) ^^^ (zeroExtendTo h<<<3) ^^^ (zeroExtendTo h<<<4))[k]=true then 1 else 0):=hc
  by_cases h1:(carryLessMul (w:=128) h reductionConstant)[k]=true<;>
    by_cases h2:(zeroExtendTo (w:=128) h ^^^ (zeroExtendTo h<<<1) ^^^ (zeroExtendTo h<<<3) ^^^ (zeroExtendTo h<<<4))[k]=true
  . rw [h1,h2]
  . rw [if_pos h1,if_neg h2] at hc';exact absurd hc' (by decide)
  . rw [if_neg h1,if_pos h2] at hc';exact absurd hc' (by decide)
  . rw [Bool.eq_false_iff.mpr h1,Bool.eq_false_iff.mpr h2]
private theorem Td (x:BitVec 128):
    BitVec.ofNat 128 (EHP x.toNat)=foldStep x:=by
  unfold EHP foldStep
  rw [Up]
  have hh:x.toNat>>>64=(highHalf x).toNat:=by
    unfold highHalf
    rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight]
    symm;apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by simpa using x.isLt)
  have hl:x.toNat &&& 0xFFFFFFFFFFFFFFFF=(lowHalf x).toNat:=by
    unfold lowHalf
    rw [BitVec.toNat_setWidth,show (0xFFFFFFFFFFFFFFFF:Nat)=2 ^ 64 -1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have hze:∀ (v:BitVec 64),(zeroExtendTo (w:=128) v).toNat=v.toNat:=fun v=>toNat_zeroExtendTo v (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_xor,BitVec.toNat_shiftLeft,hze, <-hh, <-hl]
  have K7:x.toNat>>>64<2 ^ 64:=by rw [hh];exact (highHalf x).isLt
  have Pn:x.toNat &&& 0xFFFFFFFFFFFFFFFF<2 ^ 64:=by rw [hl];exact (lowHalf x).isLt
  have hsh:∀ s≤4,((x.toNat>>>64)<<<s)<2 ^ 128:=by
    intro s hs;rw [Nat.shiftLeft_eq]
    calc (x.toNat>>>64)*2 ^ s<2 ^ 64*2 ^ s:=Nat.mul_lt_mul_of_pos_right K7 (by positivity)
      _<=2 ^ 64*2 ^ 4:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hs)
      _<2 ^ 128:=by decide
  rw [Nat.mod_eq_of_lt (hsh 1 (by omega)),Nat.mod_eq_of_lt (hsh 3 (by omega)),Nat.mod_eq_of_lt (hsh 4 (by omega))]
  have hbound:((x.toNat &&& 0xFFFFFFFFFFFFFFFF) ^^^ (x.toNat>>>64) ^^^ ((x.toNat>>>64)<<<1) ^^^
      ((x.toNat>>>64)<<<3) ^^^ ((x.toNat>>>64)<<<4))<2 ^ 128:=by
    repeat' apply Nat.xor_lt_two_pow
    . exact lt_trans Pn (by decide)
    . exact lt_trans K7 (by decide)
    . exact hsh 1 (by omega)
    . exact hsh 3 (by omega)
    . exact hsh 4 (by omega)
  rw [Nat.mod_eq_of_lt hbound]
  have Bhj:∀ a b c d e:Nat,a ^^^ b ^^^ c ^^^ d ^^^ e=(b ^^^ c ^^^ d ^^^ e) ^^^ a:=by
    intro a b c d e
    calc a ^^^ b ^^^ c ^^^ d ^^^ e
        =a ^^^ (b ^^^ c ^^^ d ^^^ e):=by simp only [Nat.xor_assoc]
      _=(b ^^^ c ^^^ d ^^^ e) ^^^ a:=Nat.xor_comm _ _
  exact Bhj _ _ _ _ _
theorem BR7 (a b:BF64):Bo4 a b=a*b:=by
  unfold Bo4 LIb
  apply BF64.toBitVec_injective
  rw [BF64.toBitVec_ofBitVec,BF64.toBitVec_mul,BF64.reduce]
  set p:=FDt (DET a.toBitVec.toNat*DET b.toBitVec.toNat)
  have UD:p<2 ^ 128:=by
    apply Ue
    intro k hk;rw [LD7];simp [show ¬ k<128 by omega]
  have h1:BitVec.ofNat 128 p=carryLessMul (w:=128) a.toBitVec b.toBitVec:=Uk a.toBitVec b.toBitVec
  have h2:BitVec.ofNat 128 (EHP p)=foldStep (carryLessMul (w:=128) a.toBitVec b.toBitVec):=by
    have:=Td (BitVec.ofNat 128 p)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt UD,h1] at this
    exact this
  have YT:EHP p<2 ^ 128:=by
    unfold EHP
    have K7:p>>>64<2 ^ 64:=by
      rw [Nat.shiftRight_eq_div_pow];exact Nat.div_lt_of_lt_mul (by simpa using UD)
    have Pn:p &&& 0xFFFFFFFFFFFFFFFF<2 ^ 64:=by
      rw [show (0xFFFFFFFFFFFFFFFF:Nat)=2 ^ 64 -1 by decide,Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_lt _ (by positivity)
    repeat' apply Nat.xor_lt_two_pow
    . exact lt_trans Pn (by decide)
    . exact lt_trans K7 (by decide)
    . rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right K7 (by decide)) (by decide)
    . rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right K7 (by decide)) (by decide)
    . rw [Nat.shiftLeft_eq];exact lt_trans (Nat.mul_lt_mul_of_pos_right K7 (by decide)) (by decide)
  have h3:BitVec.ofNat 128 (EHP (EHP p))=foldStep (foldStep (carryLessMul (w:=128) a.toBitVec b.toBitVec)):=by
    have:=Td (BitVec.ofNat 128 (EHP p))
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt YT,h2] at this
    exact this
  apply BitVec.eq_of_toNat_eq
  unfold lowHalf
  rw [<-h3,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide)]
def CWy (a:BF64):BF64:=Bo4 a a
theorem EWM (a:BF64):CWy a=a ^ 2:=by
  rw [sq,CWy,BR7]
def C6I:BF64 ->Nat ->BF64
  | a,0=>a
  | a,k+1=>C6I (Bo4 a a) k
theorem HSY (a:BF64) (k:Nat):C6I a k=a ^ (2 ^ k):=by
  induction k generalizing a with
  | zero=>simp [C6I]
  | succ k ih=>rw [C6I,ih,BR7, <-_root_.sq, <-pow_mul,pow_succ']
theorem CCl (a:BF64):a ^ 2=CWy a:=(EWM a).symm
theorem CCm (a:BF64):a ^ 3=Bo4 a (CWy a):=by
  rw [BR7,EWM];ring
theorem CCn (a:BF64):a ^ 4=CWy (CWy a):=by
  rw [EWM,EWM];ring
end FastBF64
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
section
abbrev HE (n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
variable {R:Type*} [CommRing R] [CharP R 2]
def leval (ι:BF64→+*R):List BF64 ->R ->R
 | [],_=>0
 | c::cs,x=>ι c*x+leval ι cs (x^2)
def plus:List BF64 ->List BF64 ->List BF64
 | [],ys=>ys
 | xs,[]=>xs
 | x::xs,y::ys=>(x+y)::plus xs ys
def scale (a:BF64) (xs:List BF64):List BF64:=xs.map (FastBF64.Bo4 a ·)
def HTe:List BF64 ->BF64 ->BF64
 | [],_=>0
 | c::cs,x=>FastBF64.Bo4 c x+HTe cs (FastBF64.CWy x)
theorem LFr:∀ (xs:List BF64) (x:BF64),HTe xs x=leval (RingHom.id _) xs x
 | [],_=>rfl
 | c::cs,x=>by
   simp only [HTe,leval,RingHom.id_apply,FastBF64.BR7,FastBF64.EWM,LFr cs]
def sq (xs:List BF64):List BF64:=0::xs.map FastBF64.CWy
def succ (xs:List BF64) (a:BF64):=plus (sq xs) (scale (HTe xs a) xs)
variable (ι:BF64→+*R)
theorem Agc (a b:List BF64) (x:R):
  leval ι (plus a b) x=leval ι a x+leval ι b x:=by
 induction a generalizing b x with
 | nil=>simp[plus,leval]
 | cons u us ih=>
  cases b with
  | nil=>simp[plus,leval]
  | cons v vs=>
   simp only[plus,leval,map_add,ih]
   ring
theorem A4J (a:BF64) (b:List BF64) (x:R):
  leval ι (scale a b) x=ι a*leval ι b x:=by
 induction b generalizing x with
 | nil=>simp[scale,leval]
 | cons u us ih=>
  change ι (FastBF64.Bo4 a u)*x+leval ι (scale a us) (x^2)=ι a*(ι u*x+leval ι us (x^2))
  rw [FastBF64.BR7]
  rw[map_mul,ih]
  ring
theorem lmap (a:List BF64) (z:BF64):
  ι (leval (RingHom.id _) a z)=leval ι a (ι z):=by
 induction a generalizing z with
 | nil=>simp[leval]
 | cons u us ih=>simp only[leval,RingHom.id_apply,map_add,map_mul,ih,map_pow]
theorem Osw (a:List BF64) (x:R):
  leval ι (a.map (fun c=>c*c)) (x^2)=(leval ι a x)^2:=by
 induction a generalizing x with
 | nil=>simp[leval]
 | cons u us ih=>
  rw[List.map_cons,leval,leval,map_mul,ih,add_pow_char _ _ 2,mul_pow,pow_two (ι u)]
theorem lsq (a:List BF64) (x:R):
  leval ι (sq a) x=(leval ι a x)^2:=by
 have hs:a.map FastBF64.CWy=a.map (fun c=>c*c):=List.map_congr_left (fun c _=>by rw [FastBF64.EWM,_root_.sq])
 rw[sq,hs,leval,map_zero,zero_mul,zero_add,Osw]
theorem H85 (a:List BF64) (x y:R):
  leval ι a (x+y)=leval ι a x+leval ι a y:=by
 induction a generalizing x y with
 | nil=>simp[leval]
 | cons u us ih=>
  simp only[leval,add_pow_char _ _ 2,ih]
  ring
theorem Pcx (a:List BF64) (u:BF64) (x:R):
  leval ι (succ a u) x=leval ι a x*leval ι a (x+ι u):=by
 rw[succ,LFr,Agc,lsq,A4J,lmap,H85]
 ring
def BEy:ℕ ->List BF64
 | 0=>[1]
 | k+1=>succ (BEy k) (HE (2^k))
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
variable {E:Type*} [CommRing E] [CharP E 2] (φ:Fld→+*E)
local notation "emb" => (φ.comp (algebraMap BF64 Fld))
theorem DnC (k:ℕ) (hk:k<=21) (x:E):
  leval emb (BEy k) x=(CCj k hk).eval₂ φ x:=by
 induction k generalizing x with
 | zero=>
  have h0:CCj 0 hk=(Polynomial.X:Fld[X]):=by
   unfold CCj
   have h1:(∏ i:Fin (2 ^ 0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=
     (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
    change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=_
    rw[Fin.prod_univ_one]
    rfl
   rw[h1]
   have hd0:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
    change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
    have hb0:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
    rw[hb0]
    exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
   rw[hd0,map_zero,sub_zero]
  rw[h0,eval₂_X]
  simp[BEy,leval]
 | succ k ih=>
  have lt:2^k<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:emb (HE (2^k))=φ (BinaryIRSProfile.domain ⟨2^k,lt⟩):=rfl
  rw[BEy,Pcx,h,ih (by omega),ih (by omega),M50 k hk]
  simp only[eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
end
section
variable {R:Type*} [CommRing R] [CharP R 2]
def shift:ℕ ->List BF64 ->List BF64
 | 0,xs=>xs
 | n+1,xs=>sq (shift n xs)
def combine (n:ℕ) (u v:BF64) (xs ys:List BF64):List BF64:=
 plus (scale u xs) (scale v (shift n ys))
variable (ι:BF64→+*R)
theorem BXK (n:ℕ) (xs:List BF64) (z:R):
  leval ι (shift n xs) z=(leval ι xs z)^(2^n):=by
 induction n with
 | zero=>simp[shift]
 | succ n ih=>rw[shift,lsq,ih,pow_succ (2:ℕ) n,pow_mul]
theorem Oss (xs:List BF64) (k:ℕ) (z:R):
  leval ι (xs++List.replicate k 0) z=leval ι xs z:=by
 induction xs generalizing z with
 | nil=>
  simp only[List.nil_append,leval]
  induction k generalizing z with
  | zero=>rfl
  | succ k ih=>
   rw[List.replicate_succ,leval,map_zero,zero_mul,zero_add]
   exact ih _
 | cons u us ih=>rw[List.cons_append,leval,ih,leval]
theorem Akr {xs ys:List BF64} {z:R} (n k:ℕ) (u v:BF64) (zs:List BF64)
  (bound:combine n u v xs ys=zs++List.replicate k 0)
  (x:leval ι xs z=0) (y:leval ι ys z=0):leval ι zs z=0:=by
 have h:leval ι (combine n u v xs ys) z=0:=by
  rw[combine,Agc,A4J,A4J,BXK,x,y,zero_pow (by positivity)]
  ring
 rwa [bound,Oss] at h
noncomputable def linear {F:Type*} [CommRing F] (η:BF64→+*F) (xs:List BF64):F[X]:=
 leval (C.comp η) xs Polynomial.X
theorem Dzp {S:Type*} [CommRing S] (φ:R→+*S) (xs:List BF64) (z:R):
  φ (leval ι xs z)=leval (φ.comp ι) xs (φ z):=by
 induction xs generalizing z with
 | nil=>simp[leval]
 | cons u us ih=>simp only[leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply]
theorem u0T {S:Type*} [CommRing S] (φ:R→+*S) (xs:List BF64) (z:S):
  (linear ι xs).eval₂ φ z=leval (φ.comp ι) xs z:=by
 have eq:(eval₂RingHom φ z).comp (C.comp ι)=φ.comp ι:=by
  ext y
  simp
 unfold linear
 change (eval₂RingHom φ z) _=_
 rw[Dzp,eq]
 simp
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
theorem Adi (M:ι ->F[X][X]) (c r:ℕ) (dc:∀ i,(M i).natDegree<=c)
  (dim:(c+1)*r<Fintype.card ι):
  ∃ w:ι ->F,w≠0/\∀ j k:ℕ,k<r ->
   (((∑ i,C (C (w i))*M i:F[X][X]).coeff j).coeff k)=0:=by
 let T:(ι ->F)→ₗ[F] (Fin (c+1) × Fin r ->F):=
  {toFun:=fun w u=>∑ i,w i*((M i).coeff u.1.val).coeff u.2.val
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum]}
 have ne:∃ w:ι ->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[<-LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 refine ⟨w,hn,?_⟩
 intro j k hk
 by_cases hj:j<c+1
 .have eq:=congrFun h (⟨j,hj⟩,⟨k,hk⟩)
  simp only[finsetSum_coeff,coeff_C_mul]
  exact eq
 have top:(∑ i,C (C (w i))*M i:F[X][X]).natDegree<=c:=
  natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le _ _).trans (dc i)
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt top (show c<j by omega)),coeff_zero]
theorem LS8 (P:ι ->F[X]) (hn:∀ i,P i≠0)
  (distinct:Function.Injective (fun i=>(P i).natDegree)) (w:ι ->F) (hw:w≠0):
  (∑ i,C (w i)*P i:F[X])≠0:=by
 classical
 have some:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=by
  by_contra h
  apply hw
  ext i
  by_contra ne
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
 obtain ⟨i,ii,imax⟩:=Finset.exists_max_image _ (fun j=>(P j).natDegree) some
 have wi:=(Finset.mem_filter.mp ii).2
 intro eq
 have h:=congrArg (fun p:F[X]=>p.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at h
 .rw[coeff_C_mul] at h
  exact mul_ne_zero wi (leadingCoeff_ne_zero.mpr (hn i)) h
 .intro j _ nj
  rw[coeff_C_mul]
  by_cases wj:w j=0
  .rw[wj,zero_mul]
  have b:=imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
  have lt:(P j).natDegree<(P i).natDegree:=lt_of_le_of_ne b (fun e=>nj (distinct e))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 .simp
def see (σ:F→+*R) (x y:R):F[X][X]→+*R:=
 eval₂RingHom (eval₂RingHom σ y) x
theorem LKs (σ:F→+*R) (x y:R) (r:ℕ) (z:y^r=0) (p:F[X][X])
  (h:∀ i j:ℕ,j<r ->(p.coeff i).coeff j=0):see σ x y p=0:=by
 have zero (i:ℕ):(eval₂RingHom σ y) (p.coeff i)=0:=by
  obtain ⟨v,hv⟩:=X_pow_dvd_iff.mpr (h i)
  rw[hv,map_mul,map_pow]
  simp[z]
 unfold see
 change p.eval₂ (eval₂RingHom σ y) x=0
 rw[eval₂_eq_sum]
 exact Finset.sum_eq_zero (fun i _=>by dsimp only;rw[zero,zero_mul])
theorem Ept (σ:F→+*R) (x y:R) (c:F):
  see σ x y (C (C c))=σ c:=by simp[see]
theorem BYq (σ:F→+*R) (x y:R) (p:F[X]):
  see σ x y (C p)=p.eval₂ σ y:=by simp[see]
theorem Hg4 (σ:F→+*R) (x y:R):see σ x y Polynomial.X=x:=by simp[see]
end
section
structure Source (F:Type) [Field F] where
 e:F[X]
 J:F[X]
 U:F[X]
 ℓ:ℕ
variable (S:Source F)
def ABj (a b c:ℕ) (p:F[X]):Prop:=
 ∃ W:F[X][X],W.natDegree<=c/\
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
  y^S.ℓ=0 ->S.J.eval₂ σ x=0 ->S.U.eval₂ σ x=0 ->IsUnit (S.e.eval₂ σ x) ->
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) p=
  (S.e.eval₂ σ x)^b*see σ x y W
variable {S} {a b c a' b' c':ℕ} {p q:F[X]}
theorem ABj.mul (h:ABj S a b c p) (g:ABj S a' b' c' q):
  ABj S (a+a') (b+b') (c+c') (p*q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W*V,natDegree_mul_le.trans (Nat.add_le_add dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,map_mul,pow_add,pow_add,mul_mul_mul_comm,
  hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
 exact mul_mul_mul_comm _ _ _ _
theorem ABj.add (h:ABj S a b c p) (g:ABj S a b c q):
  ABj S a b c (p+q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W+V,(natDegree_add_le _ _).trans (max_le dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_add,map_add,mul_add,mul_add,hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
theorem ABj.const (S:Source F) (z:F):ABj S 0 0 0 (C z):=by
 refine ⟨C (C z),(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[Ept]
theorem ABj.pow (h:ABj S a b c p) (n:ℕ):
  ABj S (n*a) (n*b) (n*c) (p^n):=by
 obtain ⟨W,dW,hW⟩:=h
 refine ⟨W^n,by rw[natDegree_pow];exact Nat.mul_le_mul_left n dW,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_pow,map_pow,Nat.mul_comm n a,Nat.mul_comm n b,pow_mul,pow_mul,
  <-mul_pow,<-mul_pow,hW R σ x y nil hJ hU he]
theorem ABj.scale (h:ABj S a b c p) (z:F):
  ABj S a b c (C z*p):=by simpa using (ABj.const S z).mul h
theorem ABj.raise (h:ABj S a b c p) (d:c<=c'):
  ABj S a b c' p:=by
 obtain ⟨W,dW,hW⟩:=h
 exact ⟨W,dW.trans d,hW⟩
theorem ABj.X (S:Source F):ABj S 0 0 1 Polynomial.X:=by
 refine ⟨Polynomial.X+C Polynomial.X,(natDegree_add_le _ _).trans (max_le
  natDegree_X.le (by rw[natDegree_C];decide)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[Hg4,BYq]
theorem ABj.shift (h:ABj S a b c p) (m:ℕ):
  ABj S a b (c+m) (p*Polynomial.X^m):=by simpa using h.mul ((ABj.X S).pow m)
end
section
variable (S:Source F)
def Cwz (r:ℕ) (p:F[X]):Prop:=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
  y^r=0 ->S.J.eval₂ σ x=0 ->S.U.eval₂ σ x=0 ->IsUnit (S.e.eval₂ σ x) ->
  (eval₂RingHom σ (x+y)) p=0
theorem BhN (P:ι ->F[X]) (a b c r M:ℕ)
  (pack:∀ i,ABj S a b c (P i))
  (deg:∀ i,(P i).natDegree<=M)
  (ind:∀ (w:ι ->F),w≠0 ->(∑ i,C (w i)*P i:F[X])≠0)
  (bound:r<=S.ℓ) (count:(c+1)*r<Fintype.card ι):
  ∃ p:F[X],p≠0/\p.natDegree<=M/\Cwz S r p:=by
 classical
 unfold ABj at pack
 choose W hd hv using pack
 obtain ⟨w,hn,hw⟩:=Adi W c r hd count
 refine ⟨_,ind w hn,natDegree_sum_le_of_forall_le _ _
  (fun i _=>(natDegree_C_mul_le _ _).trans (deg i)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 have zs:=LKs σ x y r nil _ hw
 have i7:y^S.ℓ=0:=pow_eq_zero_of_le bound nil
 apply (he.pow a).mul_right_inj.mp
 rw[mul_zero,map_sum,Finset.mul_sum]
 trans (S.e.eval₂ σ x)^b*see σ x y (∑ i,C (C (w i))*W i)
 .rw[map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_mul,Ept,show (eval₂RingHom σ (x+y)) (C (w i))=σ (w i) by simp,mul_left_comm,
   mul_left_comm ((S.e.eval₂ σ x)^b),hv i R σ x y i7 hJ hU he]
 rw[zs,mul_zero]
theorem interpolate (P:ι ->F[X]) (a b c r M:ℕ)
  (pack:∀ i,ABj S a b c (P i))
  (nz:∀ i,P i≠0) (deg:∀ i,(P i).natDegree<=M)
  (inj:Function.Injective (fun i=>(P i).natDegree))
  (bound:r<=S.ℓ) (count:(c+1)*r<Fintype.card ι):
  ∃ p:F[X],p≠0/\p.natDegree<=M/\Cwz S r p:=by
 exact BhN S P a b c r M pack deg (LS8 P nz inj) bound count
theorem Cwz.mul [CharP F 2] (r:ℕ) (p:F[X])
  (univ:Cwz S r p) {L:Type} [Field L] (φ:F→+*L)
  (x:L) (hx:(S.J.map φ).eval x=0) (hy:(S.U.map φ).eval x=0)
  (he:(S.e.map φ).eval x≠0):((Polynomial.X:L[X])-C x)^r∣(p.map φ):=by
 let I:=Ideal.span ({((Polynomial.X:L[X])-C x)^r}:Set L[X])
 let A:=L[X] ⧸ I
 let q:L[X]→+*A:=Ideal.Quotient.mk I
 change _∣_
 rw[<-Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q (p.map φ)=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 let:Nontrivial A:=ht
 let z:L→+*A:=q.comp C
 let σ:F→+*A:=z.comp φ
 have:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:(q ((Polynomial.X:L[X])-C x))^r=0:=by
  rw[<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ex (p:F[X]):p.eval₂ σ (z x)=z ((p.map φ).eval x):=by
  have e:eval₂RingHom σ (z x)=z.comp ((evalRingHom x).comp (mapRingHom φ)):=by
   ext<;>simp[σ]
  exact DFunLike.congr_fun e p
 have e:eval₂RingHom σ (z x+q ((Polynomial.X:L[X])-C x))=q.comp (mapRingHom φ):=by
  ext<;>simp[σ,z]
 have h:=univ A σ (z x) (q ((Polynomial.X:L[X])-C x)) nil
  (by rw[ex,hx,map_zero]) (by rw[ex,hy,map_zero]) (by rw[ex];exact (isUnit_iff_ne_zero.mpr he).map z)
 rw[e] at h
 exact h
end
section
def AFa (p:F[X]):F[X][X]:=p.map C
def step (p:F[X]):F[X][X]:=(AFa p).comp (Polynomial.X+C Polynomial.X)
theorem AiC (p:F[X]):(AFa p).natDegree<=p.natDegree:=natDegree_map_le
theorem EqY (p:F[X]):(step p).natDegree<=p.natDegree:=by
 apply natDegree_comp_le.trans
 simpa using Nat.mul_le_mul (AiC p) (show (Polynomial.X+C Polynomial.X:F[X][X]).natDegree<=1 from
  (natDegree_add_le _ _).trans (max_le natDegree_X.le (by rw[natDegree_C];decide)))
theorem A5b (σ:F→+*R) (x y:R) (p:F[X]):
  see σ x y (AFa p)=p.eval₂ σ x:=by
 have eq:(see σ x y).comp (mapRingHom C)=eval₂RingHom σ x:=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
theorem FmC (σ:F→+*R) (x y:R) (p:F[X]):
  see σ x y (step p)=p.eval₂ σ (x+y):=by
 have eq:(see σ x y).comp ((eval₂RingHom C (Polynomial.X+C Polynomial.X)).comp
   (mapRingHom C))=eval₂RingHom σ (x+y):=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
def BBq (f:F[X]):Prop:=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
  f.eval₂ σ (x+y)=f.eval₂ σ x+f.eval₂ σ y
open ucw in
theorem add_linear [CharP F 2] (ι:BF64→+*F) (xs:List BF64):BBq (linear ι xs):=by
 intro R _ _ σ x y
 rw[u0T,u0T,u0T,H85]
variable (S:Source F)
theorem O2g (h p:F[X]) (add:BBq h) (eq:S.J=h*S.e+p):
  ABj S 1 0 (S.e.natDegree+max S.e.natDegree p.natDegree) S.J:=by
 let W:=(AFa S.e*step S.e)*C h+AFa S.e*step p-AFa p*step S.e
 refine ⟨W,?_,?_⟩
 .have a:=natDegree_mul_le.trans (Nat.add_le_add (AiC S.e) (EqY S.e))
  have b:((AFa S.e*step S.e)*C h).natDegree<=S.e.natDegree+S.e.natDegree:=by
   apply natDegree_mul_le.trans
   simpa using Nat.add_le_add a (natDegree_C h).le
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (b.trans (Nat.add_le_add_left (le_max_left _ _) _))
   (natDegree_mul_le.trans (Nat.add_le_add (AiC S.e) ((EqY p).trans (le_max_right _ _))))))
   (natDegree_mul_le.trans (by rw[Nat.add_comm];exact Nat.add_le_add (EqY S.e) ((AiC p).trans (le_max_right _ _)))))
 intro R _ _ σ x y nil hJ hU he
 rw[eq,eval₂_add,eval₂_mul] at hJ
 unfold W
 simp only[eq,pow_one,pow_zero,one_mul,map_sub,map_add,map_mul,A5b,FmC,BYq]
 change S.e.eval₂ σ x*(h.eval₂ σ (x+y)*S.e.eval₂ σ (x+y)+p.eval₂ σ (x+y))=_
 rw[add R σ x y]
 linear_combination S.e.eval₂ σ (x+y)*hJ
theorem O2i:ABj S 1 0 (S.e.natDegree+S.e.natDegree) S.e:=by
 refine ⟨AFa S.e*step S.e,natDegree_mul_le.trans (Nat.add_le_add (AiC _) (EqY _)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,A5b,FmC,pow_one,pow_zero,one_mul]
 rfl
theorem CxH [CharP R 2] (σ:F→+*R) (x y:R) (j:ℕ)
  (nil:y^(2^j)=0) (p:F[X]):
  (p.eval₂ σ (x+y))^(2^j)=(p.eval₂ σ x)^(2^j):=by
 have eq:(frobenius R 2 ^ j).comp (eval₂RingHom σ (x+y))=
   (frobenius R 2 ^ j).comp (eval₂RingHom σ x):=by
  ext<;>simp[iterate_frobenius,nil]
 simpa [iterate_frobenius] using DFunLike.congr_fun eq p
theorem O2h (l p:F[X]) (j:ℕ) (pow:S.ℓ=2^j) (add:BBq l)
  (eq:S.U=l*S.e^S.ℓ+p^S.ℓ):ABj S 0 S.ℓ 0 S.U:=by
 refine ⟨C l,(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[eq,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow] at hU
 rw[pow_zero,one_mul,BYq,eq]
 change (l*S.e^S.ℓ+p^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow,CxH σ x y j nil,CxH σ x y j nil,
  add R σ x y]
 linear_combination hU
theorem OtW (j:ℕ) (pow:S.ℓ=2^j):ABj S 0 S.ℓ 0 (S.e^S.ℓ):=by
 refine ⟨1,natDegree_one.le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[pow_zero,one_mul,map_one,mul_one]
 change (S.e^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_pow,pow,CxH σ x y j nil]
end
section
def Au8 (S:Source F) (a b c d:ℕ):Prop:=
 ∃ p:F[X],p≠0/\p.natDegree=d/\ABj S a b c p
def Cut (S:Source F) (B:ℕ):Prop:=
 ∃ r:ℕ,0<r/\∃ p:F[X],p≠0/\p.natDegree<(B+1)*r/\Cwz S r p
variable {S:Source F} {a b c d a' b' c' d':ℕ}
theorem Au8.mul (h:Au8 S a b c d) (g:Au8 S a' b' c' d'):
  Au8 S (a+a') (b+b') (c+c') (d+d'):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 obtain ⟨q,hq,dq,cq⟩:=g
 exact ⟨_,mul_ne_zero hp hq,by rw[natDegree_mul hp hq,dp,dq],cp.mul cq⟩
theorem Au8.pow (h:Au8 S a b c d) (i:ℕ):
  Au8 S (i*a) (i*b) (i*c) (i*d):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,pow_ne_zero i hp,by rw[natDegree_pow,dp],cp.pow i⟩
theorem Au8.mix (h:Au8 S a b c d) (g:Au8 S a b c (d+d'))
  (m i:ℕ) (le:i<=m):
  Au8 S (m*a) (m*b) (m*c) (m*d+i*d'):=by
 have t:=(h.pow (m-i)).mul (g.pow i)
 rw[Nat.mul_add i d d',<-Nat.add_assoc,<-Nat.add_mul,<-Nat.add_mul,<-Nat.add_mul,
  <-Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
theorem Au8.shift (h:Au8 S a b c d) (i:ℕ):
  Au8 S a b (c+i) (d+i):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,mul_ne_zero hp (pow_ne_zero i X_ne_zero),
  by rw[natDegree_mul hp (pow_ne_zero _ X_ne_zero),dp,natDegree_X_pow],cp.shift i⟩
theorem Au8.raise (h:Au8 S a b c d) (le:c<=c'):
  Au8 S a b c' d:=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨p,hp,dp,cp.raise le⟩
theorem HUw (T:ι ->ℕ) (h:∀ i,Au8 S a b c (T i))
  (r B:ℕ) (pos:0<r) (low:r<=S.ℓ)
  (distinct:Function.Injective T) (high:∀ i,T i<(B+1)*r)
  (count:(c+1)*r<Fintype.card ι):Cut S B:=by
 unfold Au8 at h
 choose P nz eq ok using h
 have inj:Function.Injective (fun i=>(P i).natDegree):=by
  intro i j ij
  apply distinct
  exact (eq i).symm.trans (ij.trans (eq j))
 have top (i:ι):(P i).natDegree<=(B+1)*r-1:=by rw[eq];exact Nat.le_sub_one_of_lt (high i)
 obtain ⟨p,hp,dp,z⟩:=interpolate S P a b c r _ ok nz top inj low count
 have hh:0<(B+1)*r:=by positivity
 exact ⟨r,pos,p,hp,by omega,z⟩
def AXS (S:Source F) (a b c d t:ℕ):Prop:=
 Au8 S a b c d/\Au8 S a b c (d+t)
theorem AXS.mix {t:ℕ} (u:AXS S a b c d t) (m:ℕ) (i:Fin (m+1)):
  Au8 S (m*a) (m*b) (m*c) (m*d+i.val*t):=u.1.mix u.2 m i.val (by omega)
theorem flat (S:Source F):AXS S 0 0 0 0 0:=by
 have o:Au8 S 0 0 0 0:=⟨1,one_ne_zero,natDegree_one,by simpa using ABj.const S 1⟩
 exact ⟨o,o⟩
theorem oD {t t' A B C D T:ℕ} (u:AXS S a b c d t) (v:AXS S a' b' c' d' t')
  (w:AXS S A B C D T) (m n l k r M:ℕ) (pos:0<r) (low:r<=S.ℓ)
  (distinct:Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1)=>
   z.1.val*t+z.2.1.val*t'+z.2.2.1.val*T+z.2.2.2.val))
  (high:m*(d+t)+n*(d'+t')+l*(D+T)+k<(M+1)*r)
  (count:(m*c+n*c'+l*C+k+1)*r<(m+1)*(n+1)*(l+1)*(k+1)):Cut S M:=by
 let T0 (z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1)):=
  (m*d+z.1.val*t)+(n*d'+z.2.1.val*t')+(l*D+z.2.2.1.val*T)+z.2.2.2.val
 have B9P (z):Au8 S (m*a+n*a'+l*A) (m*b+n*b'+l*B) (m*c+n*c'+l*C+k) (T0 z):=
  (((u.mix m z.1).mul (v.mix n z.2.1)).mul (w.mix l z.2.2.1) |>.shift z.2.2.2.val).raise (by omega)
 apply HUw T0 B9P r M pos low
 .intro x y eq
  unfold T0 at eq
  apply distinct
  dsimp only
  omega
 .intro z
  unfold T0
  rw[Nat.mul_add,Nat.mul_add,Nat.mul_add] at high
  have:=Nat.mul_le_mul_right t (show z.1.val<=m by omega)
  have:=Nat.mul_le_mul_right t' (show z.2.1.val<=n by omega)
  have:=Nat.mul_le_mul_right T (show z.2.2.1.val<=l by omega)
  omega
 .simp only[Fintype.card_prod,Fintype.card_fin]
  simpa only [Nat.mul_assoc] using count
end
section
def pick (p q:F[X]) (i:Bool):F[X]:=if i then p else q
theorem pair_zero {p q:F[X]} (pn:p≠0) (WU:IsCoprime p q)
  (f:Bool ->F[X]) (df:(f false).natDegree<p.natDegree)
  (zero:(∑ i,pick p q i*f i)=0):∀ i,f i=0:=by
 simp only[Fintype.sum_bool,pick,if_true,Bool.false_eq_true,if_false] at zero
 have dv:p∣f false:=WU.dvd_of_dvd_mul_left
  ⟨-f true,by linear_combination zero⟩
 have hz:f false=0:=by
  by_contra ne
  exact (not_le_of_gt df) (natDegree_le_of_dvd dv ne)
 rw[hz,mul_zero,add_zero] at zero
 rintro (_|_)
 .exact hz
 .exact (mul_eq_zero.mp zero).resolve_left pn
def BDs (p q u v:F[X]) (k:ℕ) (i:Bool × Bool × Fin (k+1)):F[X]:=
 pick p q i.1*pick u v i.2.1*Polynomial.X^i.2.2.val
def row {k:ℕ} (w:Fin (k+1) ->F):F[X]:=∑ i,C (w i)*Polynomial.X^i.val
theorem BYu {k:ℕ} (w:Fin (k+1) ->F):(row w).natDegree<=k:=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
theorem row_zero {k:ℕ} (w:Fin (k+1) ->F) (z:row w=0) (i:Fin (k+1)):w i=0:=by
 by_contra h
 have ne:w≠0:=fun eq=>h (congrFun eq i)
 apply LS8 (fun j:Fin (k+1)=>(Polynomial.X:F[X])^j.val)
  (fun j=>pow_ne_zero _ X_ne_zero) _ w ne z
 intro l m eq
 simpa only [natDegree_X_pow,Fin.val_inj] using eq
theorem SyR {p q u v:F[X]} (k:ℕ) (pn:p≠0) (un:u≠0)
  (pc:IsCoprime p q) (uc:IsCoprime u v) (dv:v.natDegree<=u.natDegree)
  (dk:k<u.natDegree) (du:u.natDegree+k<p.natDegree)
  (w:Bool × Bool × Fin (k+1) ->F) (hn:w≠0):
  (∑ i,C (w i)*BDs p q u v k i)≠0:=by
 let r (i j:Bool):=row (fun t=>w (i,j,t))
 let f (i:Bool):=∑ j,pick u v j*r i j
 have df:(f false).natDegree<=u.natDegree+k:=by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact dv) (BYu _)
 have eq:(∑ i,C (w i)*BDs p q u v k i)=∑ i,pick p q i*f i:=by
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
  unfold BDs
  ring
 rw[eq]
 intro z
 have fz:=pair_zero pn pc f (df.trans_lt du) z
 apply hn
 funext ⟨i,j,t⟩
 have rz:=pair_zero un uc (r i) ((BYu _).trans_lt dk) (fz i)
 exact row_zero _ (rz j) t
theorem Ofs (S:Source F) (c k M:ℕ)
  (pc:IsCoprime S.J S.e) (uc:IsCoprime S.U (S.e^S.ℓ))
  (pn:S.J≠0) (un:S.U≠0)
  (pj:ABj S 1 0 c S.J) (pe:ABj S 1 0 c S.e)
  (pu:ABj S 0 S.ℓ 0 S.U) (pv:ABj S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree<=S.J.natDegree) (dv:(S.e^S.ℓ).natDegree<=S.U.natDegree)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3<=S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=BDs S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):ABj S 1 S.ℓ (c+k) (P z):=by
  have a:ABj S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:ABj S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,BDs] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val<=c+k by omega)
 have top (z):(P z).natDegree<=S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  .apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  .rw[natDegree_X_pow];omega
 have Ikv:(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,MG⟩:=BhN S P 1 S.ℓ (c+k) 3 _ pk top
  (SyR k pn un pc uc dv dk du) low Ikv
 exact ⟨3,by decide,p,hp,dp.trans_lt high,MG⟩
end
section
structure Frame (S:Source F) (P D:ℕ) (h l p:F[X]):Prop where
 len:S.ℓ=P
 pow:∃ j,P=2^j
 jn:S.J≠0
 en:S.e≠0
 un:S.U≠0
 red:IsCoprime S.J S.e
 AsZ:IsCoprime S.U (S.e^S.ℓ)
 high:BBq h
 low:BBq l
 ej:S.J=h*S.e+p
 eu:S.U=l*S.e^S.ℓ+p^S.ℓ
 jd:S.J.natDegree=S.e.natDegree+D
 top:S.U.natDegree=max (P*S.e.natDegree+P/2) (P*p.natDegree)
variable {S:Source F} {P D:ℕ} {h l p:F[X]}
theorem Frame.pack (f:Frame S P D h l p) {c:ℕ}
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree<=c):
  ABj S 1 0 c S.J/\ABj S 1 0 c S.e/\
  ABj S 0 S.ℓ 0 S.U/\ABj S 0 S.ℓ 0 (S.e^S.ℓ):=by
 obtain ⟨j,hj⟩:=f.pow
 exact ⟨(O2g S h p f.high f.ej).raise bound,(O2i S).raise
  ((Nat.add_le_add_left (le_max_left S.e.natDegree p.natDegree) _).trans bound),
  O2h S l p j (f.len.trans hj) f.low f.eu,OtW S j (f.len.trans hj)⟩
theorem Frame.Ag5 (f:Frame S P D h l p) {d c T:ℕ}
  (ed:S.e.natDegree=d) (yd:S.U.natDegree=P*d+T)
  (bound:d+max d p.natDegree<=c):
  AXS S 1 0 c d D/\AXS S 0 P 0 (P*d) T:=by
 obtain ⟨a,b,c0,e⟩:=f.pack (c:=c) (by rwa [ed])
 have le:=f.len
 rw[le] at c0 e
 exact ⟨⟨⟨S.e,f.en,ed,b⟩,⟨S.J,f.jn,by rw[f.jd,ed],a⟩⟩,
  ⟨⟨_,pow_ne_zero P f.en,by rw[natDegree_pow,ed],e⟩,⟨S.U,f.un,yd,c0⟩⟩⟩
theorem Frame.smallSquare (f:Frame S P D h l p) (c k M:ℕ)
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree<=c)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3<=P) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 obtain ⟨a,b,c0,e⟩:=f.pack bound
 exact Ofs S c k M f.red f.AsZ f.jn f.un a b c0 e
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len,f.top];omega) dk du
  (by rwa [f.len]) high count
theorem Frame.direct (f:Frame S P D h l p) (M:ℕ) (b:S.U.natDegree<=M):
  Cut S M:=by
 refine ⟨1,by decide,S.U,f.un,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 rw[nil,add_zero]
 exact hU
theorem Frame.cap32 (f:Frame S 128 16384 h l p) (y:S.U.natDegree<=15104):
  Cut S ((17408+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree<=8704
 .exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 236 768 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
theorem Frame.cap64 (f:Frame S 256 8192 h l p) (y:S.U.natDegree<=7808):
  Cut S ((8448+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree<=4224
 .exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 60 192 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
variable [CharP F 2] (η:BF64→+*F)
def pI (xs:List BF64) (n:ℕ):BF64:=xs[n]?.getD 0
theorem F9O (u:BF64) (xs:List BF64):
  linear η (u::xs)=C (η u)*Polynomial.X+expand F 2 (linear η xs):=by
 have t:=u0T η C xs ((Polynomial.X:F[X])^2)
 exact congrArg (fun p=>C (η u)*Polynomial.X+p) t.symm
theorem uek (xs:List BF64) (n:ℕ):
  (linear η xs).coeff (2^n)=η (pI xs n):=by
 induction xs generalizing n with
 | nil=>simp[linear,leval,pI]
 | cons u xs ih=>
  rw[F9O,coeff_add,coeff_C_mul,coeff_X]
  cases n with
  | zero=>
   rw[pow_zero,coeff_expand (by decide:0<(2:ℕ)),ite_eq_right (by decide:¬ (2:ℕ)∣1)]
   simp[pI]
  | succ n=>
   have ne:2^(n+1)≠(1:ℕ):=ne_of_gt (one_lt_pow₀ (by decide) (by omega))
   rw[ite_eq_right (by omega),mul_zero,zero_add,pow_succ,
    coeff_expand_mul (by decide:0<(2:ℕ)),ih]
   simp[pI]
theorem ujC (xs:List BF64) (i:ℕ) (len:xs.length<=i+1):
  (linear η xs).natDegree<=2^i:=by
 induction xs generalizing i with
 | nil=>simp[linear,leval]
 | cons u xs ih=>
  rw[F9O]
  apply (natDegree_add_le _ _).trans
  apply max_le
  .exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X];exact Nat.one_le_pow _ _ (by decide))
  rw[natDegree_expand]
  cases i with
  | zero=>
   have:xs=[]:=List.eq_nil_of_length_eq_zero (by simp only[List.length_cons] at len;omega)
   simp[this,linear,leval]
  | succ i=>
   rw[pow_succ]
   exact Nat.mul_le_mul_right _ (ih _ (by simp only[List.length_cons] at len;omega))
theorem udv (xs:List BF64) (i:ℕ) (len:xs.length<=i+1)
  (nz:pI xs i≠0):(linear η xs).natDegree=2^i:=by
 refine le_antisymm (ujC η xs i len) (le_natDegree_of_ne_zero ?_)
 rw[uek]
 exact (map_ne_zero η).mpr nz
theorem usv (xs:List BF64) (n:ℕ) (ne:(linear η xs).coeff n≠0):
  ∃ j,n=2^j:=by
 induction xs generalizing n with
 | nil=>simp[linear,leval] at ne
 | cons u xs ih=>
  by_cases h:n=1
  .exact ⟨0,h⟩
  rw[F9O,coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega),
   mul_zero,zero_add,coeff_expand (by decide:0<(2:ℕ))] at ne
  split at ne
  .obtain ⟨j,hj⟩:=ih _ ne
   exact ⟨j+1,by rw[pow_succ,<-hj];omega⟩
  contradiction
end
section
def dot (i:ℕ) (w xs:List BF64):BF64:=
 match w with
 | []=>0
 | a::w=>FastBF64.Bo4 a (pI xs i)+dot (i+1) w xs
variable (η:BF64→+*F)
def AUS (i:ℕ) (w:List BF64) (p:F[X]):F:=
 match w with
 | []=>0
 | a::w=>η a*p.coeff (2^i)+AUS (i+1) w p
theorem B4v (i:ℕ) (w:List BF64):AUS η i w 0=0:=by
 induction w generalizing i<;>simp_all [AUS]
theorem BSA (i:ℕ) (w:List BF64) (p q:F[X]):
  AUS η i w (p+q)=AUS η i w p+AUS η i w q:=by
 induction w generalizing i with
 | nil=>simp[AUS]
 | cons a w ih=>rw[AUS,AUS,AUS,ih,coeff_add];ring
theorem BQg (i:ℕ) (w:List BF64) (z:F) (p:F[X]):
  AUS η i w (C z*p)=z*AUS η i w p:=by
 induction w generalizing i with
 | nil=>simp[AUS]
 | cons a w ih=>rw[AUS,AUS,ih,coeff_C_mul];ring
omit [Fintype ι] in
theorem IfS (i:ℕ) (w:List BF64) (p:ι ->F[X]) (s:Finset ι):
  AUS η i w (∑ j∈s,p j)=∑ j∈s,AUS η i w (p j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[B4v]
 | @insert a s ne ih=>rw[Finset.sum_insert ne,Finset.sum_insert ne,BSA,ih]
theorem B88 (i:ℕ) (w:List BF64) (p q:F[X])
  (oY:∀ j,i<=j ->j< i+w.length ->p.coeff (2^j)=q.coeff (2^j)):
  AUS η i w p=AUS η i w q:=by
 induction w generalizing i with
 | nil=>rfl
 | cons a w ih=>
  rw[List.length_cons] at oY
  rw[AUS,AUS,oY i le_rfl (by omega),ih (i+1)
   (fun j lo hi=>oY j (by omega) (by omega))]
variable [CharP F 2]
theorem ui0 (i:ℕ) (w xs:List BF64):
  AUS η i w (linear η xs)=η (dot i w xs):=by
 induction w generalizing i with
 | nil=>simp[dot,AUS]
 | cons a w ih=>rw[dot,FastBF64.BR7,AUS,map_add,map_mul,uek,ih]
theorem ujc (n:ℕ) (xs:List BF64):
  (linear η xs)^(2^n)=linear η (shift n xs):=by
 unfold linear
 rw[BXK]
theorem recover [DecidableEq ι] (n:ℕ) (w rows:ι ->List BF64) (P:ι ->F[X])
  (U4:∀ i j,dot n (w i) (rows j)=if i=j then 1 else 0)
  (Tf:∀ i j k,n<=k ->k<n+(w i).length ->(P j).coeff (2^k)=
   (linear η (rows j)).coeff (2^k))
  (v:ι ->F) (ne:v≠0):(∑ j,C (v j)*P j)≠0:=by
 classical
 intro eq
 apply ne
 funext i
 have t:=congrArg (AUS η n (w i)) eq
 rw[B4v,IfS,Finset.sum_eq_single i] at t
 .rw[BQg,B88 η n (w i) _ _ (Tf i i),ui0,U4,
   ite_eq_left rfl,map_one,mul_one] at t
  exact t
 .intro j _ nj
  rw[BQg,B88 η n (w i) _ _ (Tf i j),ui0,U4,
   ite_eq_right (Ne.symm nj),map_zero,mul_zero]
 simp
end
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
def ATk (p:F[X]):Prop:=∀ n:ℕ,0<n ->p.coeff n≠0 ->∃ j,n=2^j
variable [CharP F 2]
theorem ueW (η:BF64→+*F) (xs:List BF64):ATk (linear η xs):=
 fun i _ ne=>usv η xs i ne
omit [CharP F 2] in
theorem u1C {p:F[X]} (d:p.natDegree<=2):ATk p:=by
 intro i hi ne
 have:=le_natDegree_of_ne_zero ne
 by_cases z:i=1
 .exact ⟨0,z⟩
 exact ⟨1,by omega⟩
omit [CharP F 2] in
theorem ATk.add {p q:F[X]} (a:ATk p) (b:ATk q):ATk (p+q):=by
 intro i hi ne
 rw[coeff_add] at ne
 by_cases hn:p.coeff i=0
 .exact b i hi (by simpa [hn] using ne)
 exact a i hi hn
theorem uiL (p:F[X]) (j i:ℕ) (nz:(p^(2^j)).coeff i≠0):
  ∃ r:ℕ,i=r*2^j/\p.coeff r≠0:=by
 by_contra hn
 apply nz
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n mem
 have ne:n*2^j≠i:=fun u=>hn ⟨n,u.symm,mem_support_iff.mp mem⟩
 rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm ne)]
theorem ATk.ASe {p:F[X]} (a:ATk p) (j:ℕ):ATk (p^(2^j)):=by
 intro i hi ne
 obtain ⟨r,rfl,hr⟩:=uiL _ _ _ ne
 obtain ⟨s,hs⟩:=a r (Nat.pos_of_mul_pos_right hi) hr
 exact ⟨s+j,by rw[hs,pow_add]⟩
omit [CharP F 2] in
theorem Ofo (P:ι ->F[X]) (v:ι ->F) (sp:∀ i,ATk (P i)):
  ATk (∑ i,C (v i)*P i):=by
 intro k hk ne
 rw[finsetSum_coeff] at ne
 obtain ⟨i,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
 rw[coeff_C_mul] at nz
 exact sp i k hk (right_ne_zero_of_mul nz)
omit [CharP F 2] in
theorem GTH (S:Source F) (P:ι ->F[X]) (k m:ℕ)
  (sp:∀ i,ATk (P i))
  (top:∀ i,(P i).natDegree<=2^(k+m))
  (univ:∀ i,Cwz S 1 (P i))
  (ind:∀ v:ι ->F,v≠0 ->(∑ i,C (v i)*P i)≠0)
  (dim:m<Fintype.card ι):Cut S (2^k):=by
 let T:(ι ->F)→ₗ[F] (Fin m ->F):=
  {toFun:=fun w j=>∑ i,w i*(P i).coeff (2^(k+j.val+1))
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum]}
 have ne:∃ w:ι ->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[<-LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 let p:=∑ i,C (w i)*P i
 have pn:p≠0:=ind _ hn
 have lo:p.natDegree<=2^k:=by
  have high:p.natDegree<=2^(k+m):=
   natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le _ _).trans (top i)
  by_contra! lt
  have nc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
  obtain ⟨j,hj⟩:=Ofo P w sp p.natDegree (lt_of_le_of_lt (Nat.zero_le _) lt) nc
  rw[hj] at lt high nc
  have j1:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lt
  have j2:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp high
  apply nc
  rw[show j=k+(j-k-1)+1 by omega]
  unfold p
  simp only[finsetSum_coeff,coeff_C_mul]
  exact congrFun h ⟨j-k-1,by omega⟩
 refine ⟨1,by decide,p,pn,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 unfold p
 rw[map_sum]
 exact Finset.sum_eq_zero fun i _=>by rw[map_mul,univ i R σ x y nil hJ hU he,mul_zero]
end
section
variable {S:Source F} {P D:ℕ} {h l p:F[X]} [CharP F 2]
omit [CharP F 2] in
theorem normalize (f:Frame S P D h l p) (e0:S.e.natDegree=0):
  ∃ q:F[X],q.natDegree<=p.natDegree/\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree/\
   Cwz S 1 (h+q)/\Cwz S 1 (l+q^P):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Cwz S 1 b):Cwz S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[<-eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[<-aa,natDegree_C_mul zn],
  by rw[<-bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_⟩
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
def orbit (a b:ℕ) (u v:F[X]):Fin (a+1) ⊕ Fin (b+1) ->F[X]
 | .inl i=>u^(2^i.val)
 | .inr j=>v^(2^j.val)
def ABT (a b:ℕ) (lo hi:List BF64):Fin (a+1) ⊕ Fin (b+1) ->List BF64
 | .inl i=>shift i.val lo
 | .inr j=>shift j.val hi
theorem u1d (η:BF64→+*F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2)
  (small:2^b*p.natDegree<2^s)
  (Ef3:2^a*S.U.natDegree<=2^(k+m)) (Ef4:2^b*S.J.natDegree<=2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) ->List BF64)
  (len:∀ i,s+(w i).length<=j)
  (inv:∀ i t,dot s (w i) (ABT a b lo hi t)=if i=t then 1 else 0):
  Cut S (2^k):=by
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply GTH S (orbit a b u v) k m
 .rintro (i|i)
  .exact ((ueW η lo).add ((u1C (dq.trans dp)).ASe j)).ASe _
  .exact ((ueW η hi).add (u1C (dq.trans dp))).ASe _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=a by omega))).trans Ef3
  .change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=b by omega))).trans Ef4
 .rintro (i|i) R _ _ σ x y nil hJ hU he
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 .apply recover η s w _ _ inv
  rintro i (t|t) n low high
  .have nj:n<j:=high.trans_le (len i)
   rw[orbit,ABT,<-ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  .rw[orbit,ABT,<-ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<=b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 .simpa only [Fintype.card_sum,Fintype.card_fin] using dim
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAnt
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl ucP
open scoped BigOperators
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private def word (i:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 (2^i))
private theorem Mp (i:ℕ) (small:i<64):
  BF64.toQuot (word i)=AdjoinRoot.mk BF64.basePoly (X^i):=by
 have unit:=BinaryField.toPoly_one_shiftLeft (w:=64) i small
 rw[Nat.shiftLeft_eq,one_mul] at unit
 unfold BF64.toQuot BF64.toPolyBF64 word
 rw[BF64.toBitVec_ofBitVec]
 exact congrArg (AdjoinRoot.mk BF64.basePoly) unit
private theorem Uq (i:ℕ) (small:i<64):word 1 ^ i=word i:=by
 apply BF64.toQuot_injective
 rw[BF64.toQuot_npow,Mp _ small,Mp 1 (by decide),pow_one,map_pow]
private theorem i8 (k:ℕ) (h:0<k) (lo:k<=21):
  word 1 ^ (2^k)≠word 1:=by
 intro eq
 let ι:=AdjoinRoot.mk BF64.basePoly
 have gen:ι X ^ (2^k)=ι X:=by
  have b:=congrArg BF64.toQuot eq
  rw[BF64.toQuot_npow,Mp 1 (by decide),pow_one] at b
  exact b
 have fixed (p:(ZMod 2)[X]):ι p ^ (2^k)=ι p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
   rw[map_add,add_pow_char_pow _ _ 2 k,hp,hq]
  | monomial n c=>
   have Ut:c=0\/c=1:=by
    have bound:=c.val_lt
    have hv:c.val=0\/c.val=1:=by omega
    have e:=ZMod.natCast_zmod_val c
    rcases hv with hc|hc
    .left;simpa [hc] using e.symm
    .right;simpa [hc] using e.symm
   rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_pow,pow_right_comm (ι X),gen]
   rcases Ut with rfl|rfl<;>simp
 have allElements (a:BF64):a ^ (2^k)=a:=by
  apply BF64.toQuot_injective
  rw[BF64.toQuot_npow]
  exact fixed (BF64.toPolyBF64 a)
 let p:BF64[X]:=X^(2^k)-X
 have two:1<2^k:=one_lt_pow₀ (by decide) h.ne'
 have pn:p≠0:=X_pow_sub_X_ne_zero two
 have inside:(Finset.univ:Finset BF64) ⊆ p.roots.toFinset:=by
  intro a _
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots pn]
  simp[IsRoot,p,allElements]
 have cnt:=(Finset.card_le_card inside).trans
  (p.roots.toFinset_card_le.trans (card_roots' p))
 rw[Finset.card_univ,BF64.card_bf64] at cnt
 have dp:p.natDegree=2^k:=natDegree_X_pow_sub_X two
 rw[dp] at cnt
 exact (Nat.not_lt_of_ge cnt) (Nat.pow_lt_pow_right (by decide) (by omega))
private noncomputable def alpha:K:=algebraMap BF64 K (word 1)
private theorem Uo (i:ℕ) (small:i<=20):LY.eval (alpha ^ i)=0:=by
 have h:2^i<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
 have ha:alpha ^ i=BinaryIRSProfile.domain ⟨2^i,h⟩:=by
  unfold alpha
  rw[<-map_pow,Uq i (by omega)]
  rfl
 rw[ha]
 exact ujw _
private theorem Ur (i:ℕ) (h:i<21):alpha^(2^21)≠alpha^(2^i):=by
 intro eq
 have cancel (j:ℕ) (u v:K) (e:u^(2^j)=v^(2^j)):u=v:=by
  induction j with
  | zero=>simpa using e
  | succ j ih=>
   rw[pow_succ,pow_mul,pow_mul] at e
   exact ih (frobenius_inj K 2 e)
 have r:(alpha ^ (2^(21-i))) ^ (2^i)=alpha ^ (2^i):=by
  rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel h.le,eq]
 have u:=cancel i _ _ r
 unfold alpha at u
 rw[<-map_pow] at u
 exact i8 (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)
private theorem l1 (p:K[X]) (z:K) (n i:ℕ)
  (lin:CQ9 p) (degree:p.natDegree=2^n) (root:p.eval (z^i)=0):
  ∑ j∈Finset.range (n+1),p.coeff (2^j)*(z ^ (2^j)) ^ i=0:=by
 classical
 have pm:StrictMono (fun j:ℕ=>(2:ℕ)^j):=
  fun _ _ hh=>Nat.pow_lt_pow_right (by decide) hh
 have incl:p.support ⊆ (Finset.range (n+1)).image (fun j:ℕ=>(2:ℕ)^j):=by
  intro u hn
  have nz:=mem_support_iff.mp hn
  obtain ⟨j,rfl⟩:=lin u nz
  have jle:=le_natDegree_of_ne_zero nz
  rw[degree] at jle
  have hj:j<n+1:=Nat.lt_succ_of_le (pm.le_iff_le.mp jle)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
 rw[eval_eq_sum] at root
 unfold Polynomial.sum at root
 rw[Finset.sum_subset incl,Finset.sum_image pm.injective.injOn] at root
 .simpa only [pow_right_comm z i] using root
 .intro n _ no
  simp only[notMem_support_iff.mp no,zero_mul]
private theorem l2 (f:K[X]) (z:K) (lin:CQ9 f)
  (deg:f.natDegree=2^21) (D25:∀ i:ℕ,i<=20 ->f.eval (z^i)=0) (p:K[X]) (hp:p.natDegree<=20):
  ∑ j∈Finset.range (21+1),f.coeff (2^j)*p.eval (z^(2^j))=0:=by
 simp only[eval_eq_sum_range,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro i hi
 have small:i<=20:=by have:=Finset.mem_range.mp hi;omega
 have e:=congrArg (fun z=>p.coeff i*z) (l1 f z 21 i lin deg (D25 i small))
 simp only[Finset.mul_sum,mul_zero] at e
 rw[<-e]
 apply Finset.sum_congr rfl
 intro j _
 ring
private theorem spectrum (f:K[X]) (z:K) (lin:CQ9 f)
  (deg:f.natDegree=2^21) (D25:∀ i:ℕ,i<=20 ->f.eval (z^i)=0)
  (DS1:∀ i:ℕ,i<21 ->z^(2^21)≠z^(2^i)) (j:ℕ) (hj:j<=21):f.coeff (2^j)≠0:=by
 classical
 have top:f.coeff (2^21)≠0:=by
  have n:f≠0:=by
   intro hn
   have:=deg
   rw[hn,natDegree_zero] at this
   omega
  rw[show (2:ℕ)^21=f.natDegree from deg.symm]
  exact leadingCoeff_ne_zero.mpr n
 by_cases eq:j=21
 .exact eq ▸ top
 have mem:j∈Finset.range 21:=Finset.mem_range.mpr (by omega)
 intro missing
 let s:=(Finset.range 21).erase j
 let q (k:ℕ):K[X]:=X-C (z^(2^k))
 let p:=∏ k∈s,q k
 have hp:p.natDegree<=20:=by
  refine (natDegree_prod_le s q).trans ?_
  simp only[q,natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,s,
   Finset.card_erase_of_mem mem,Finset.card_range]
  decide
 have wt:=l2 f z lin deg D25 p hp
 rw[Finset.sum_eq_single_of_mem 21 (by decide)] at wt
 .apply (mul_ne_zero top _) wt
  unfold p
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have kh:=Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  simpa [q] using sub_ne_zero.mpr (DS1 k kh)
 .intro k hk kt
  by_cases ej:k=j
  .rw[ej,missing,zero_mul]
  have m:k∈s:=Finset.mem_erase.mpr ⟨ej,Finset.mem_range.mpr (by
   have:=Finset.mem_range.mp hk
   omega)⟩
  have val:p.eval (z^(2^k))=0:=by
   unfold p
   rw[eval_prod]
   exact Finset.prod_eq_zero m (by simp[q])
  rw[val,mul_zero]
def Ick (f:K[X]):Prop:=∀ j:ℕ,j<=21 ->f.coeff (2^j)≠0
private theorem Um (f:K[X]) (lin:CQ9 f) (d:f.natDegree=2^21)
  (r:∀ i:ℕ,i<=20 ->f.eval (alpha^i)=0):Ick f:=
 spectrum f alpha lin d r Ur
theorem SO2:Ick LY:=
 Um LY (Eq.mp (congrArg CQ9 upX)
  (uzT 21 le_rfl).1) udu Uo
end ProximityPrize.SubmissionBinaryLower.uAnt
end
end UnitGroupOfLocatorSpectrum6422
section UnitGroupOfTerminalJetRank9144
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
variable {P:ℕ} {E p q f g:F[X]}
structure Pattern (P:ℕ) (E p f:F[X]):Prop where
 sparse:ATk f
 EYE:∀ i,¬ P∣i→p.coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
theorem Pattern.add (a:Pattern P E p f) (b:Pattern P E q g):
  Pattern P E (p+q) (f+g):=by
 refine ⟨a.sparse.add b.sparse,?_⟩
 intro i hi
 rw[coeff_add,coeff_add,a.EYE i hi,b.EYE i hi,mul_add]
theorem Pattern.scale (a:Pattern P E p f) (z:F):
  Pattern P E (C z*p) (C z*f):=by
 constructor
 .intro i hi hn
  rw[coeff_C_mul] at hn
  exact a.sparse i hi (right_ne_zero_of_mul hn)
 intro i hi
 rw[coeff_C_mul,coeff_C_mul,a.EYE i hi,mul_left_comm]
theorem Pattern.degree (a:Pattern P E p f) (i:ℕ) (di:p.natDegree=E.natDegree+i)
  (ip:0< i) (np:¬ P∣i):∃ t,i=2^t:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at di;omega
 have hc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
 rw[di,a.EYE i np] at hc
 exact a.sparse i ip (right_ne_zero_of_mul hc)
theorem Pattern.skip (a:Pattern P E p f) (u v:ℕ)
  (Kw:p.natDegree<E.natDegree+v)
  (O1:∀ i:ℕ,u< i→i<v ->¬P∣i/\¬∃ j,i=2^j):
  p.natDegree<=E.natDegree+u:=by
 by_contra! h
 obtain ⟨np,nj⟩:=O1 (p.natDegree-E.natDegree) (by omega) (by omega)
 exact nj (a.degree _ (by omega) (by omega) np)
theorem Pattern.cancel (a:Pattern P E p f) (b:Pattern P E q g)
  (u v:ℕ) (Kw:p.natDegree<=E.natDegree+v) (dq:q.natDegree=E.natDegree+v)
  (pos:0<v) (O1:∀ i:ℕ,u< i→i<v ->¬P∣i/\¬∃ j,i=2^j):
  ∃ z,(p+C z*q).natDegree<=E.natDegree+u:=by
 let z:= -p.coeff (E.natDegree+v)/q.leadingCoeff
 refine ⟨z,(a.add (b.scale z)).skip u v ?_ O1⟩
 have le:(p+C z*q).natDegree<=E.natDegree+v:=
  (natDegree_add_le _ _).trans (max_le Kw ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(p+C z*q).natDegree=E.natDegree+v:=by omega
 have n:p+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(p+C z*q).coeff (p+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (E.natDegree+v)=q.leadingCoeff by rw[<-dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]
variable [CharP F 2]
theorem Cwx (E:F[X]) (j i:ℕ) (ni:¬ 2^j∣i):(E^(2^j)).coeff i=0:=by
 by_contra ne
 obtain ⟨r,h,_⟩:=uiL _ _ _ ne
 exact ni ⟨r,by rwa [Nat.mul_comm]⟩
theorem JqJ (e f:F[X]) (j:ℕ) (sf:ATk f):
  Pattern (2^j) (e^(2^j)) (e^(2^j)*f) f:=by
 let E:=e^(2^j)
 have pd:2^j∣E.natDegree:=by rw[show E.natDegree=2^j*e.natDegree from natDegree_pow _ _];exact dvd_mul_right _ _
 refine ⟨sf,?_⟩
 intro i ni
 change (E*f).coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
 rw[coeff_mul,Finset.sum_eq_single (E.natDegree,i)]
 .rfl
 .rintro ⟨u,v⟩ mem ne
  have eq:u+v=E.natDegree+i:=Finset.mem_antidiagonal.mp mem
  change E.coeff u*f.coeff v=0
  by_cases c:E.coeff u=0
  .rw[c,zero_mul]
  by_cases d:f.coeff v=0
  .rw[d,mul_zero]
  have vu:u<E.natDegree:=by
   have:=le_natDegree_of_ne_zero c
   by_contra! h
   apply ne
   exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  obtain ⟨r,hr,_⟩:=uiL _ _ _ c
  have ud:2^j∣u:=⟨r,by rwa [Nat.mul_comm]⟩
  have dv:2^j∣E.natDegree-u:=Nat.dvd_sub pd ud
  have ll:=Nat.le_of_dvd (show 0<E.natDegree-u by omega) dv
  obtain ⟨k,hk⟩:=sf v (by omega) d
  have le:j<=k:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (by omega)
  have vd:2^j∣v:=by rw[hk];exact pow_dvd_pow _ le
  have m:=dvd_add ud vd
  rw[eq] at m
  exact False.elim (ni ((Nat.dvd_add_right pd).mp m))
 .intro notMem
  exact False.elim (notMem (Finset.mem_antidiagonal.mpr rfl))
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} [CharP F 2]
def denom (S:Source F) (r:ℕ):=(S.e^S.ℓ)^r
def oI (S:Source F) (r i:ℕ):=(S.e^S.ℓ)^(r-i)*S.U^i
omit [CharP F 2] in
theorem DPM (S:Source F) (r:ℕ):
  (denom S r).natDegree=r*(S.ℓ*S.e.natDegree):=by
 rw[denom,natDegree_pow,natDegree_pow]
omit [CharP F 2] in
theorem EWf (S:Source F) (r:ℕ) (en:S.e≠0):denom S r≠0:=
 pow_ne_zero _ (pow_ne_zero _ en)
omit [CharP F 2] in
theorem Frame.jet_deg (f:Frame S P D h l p) {T i r:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (le:i<=r):
  (oI S r i).natDegree=(denom S r).natDegree+i*T:=by
 rw[oI,natDegree_mul (pow_ne_zero _ (pow_ne_zero _ f.en)) (pow_ne_zero _ f.un),natDegree_pow,
  natDegree_pow,natDegree_pow,dt,DPM,f.len,Nat.mul_add,<-Nat.add_assoc,<-Nat.add_mul,
  Nat.sub_add_cancel le]
omit [CharP F 2] in
theorem Frame.jet_pack (f:Frame S P D h l p) {i r:ℕ} (le:i<=r):
  ABj S 0 (r*S.ℓ) 0 (oI S r i):=by
 obtain ⟨_,_,u,e⟩:=f.pack le_rfl
 have t:=(e.pow (r-i)).mul (u.pow i)
 rw[Nat.mul_zero,Nat.mul_zero,zero_add,<-Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
omit [CharP F 2] in
theorem Frame.denom_pack (f:Frame S P D h l p) (r:ℕ):
  ABj S 0 (r*S.ℓ) 0 (denom S r):=by
 obtain ⟨_,_,_,e⟩:=f.pack le_rfl
 simpa [denom] using e.pow r
theorem Frame.pattern (f:Frame S P D h l p) {q:F[X]} (sq:ATk q) (r:ℕ):
  Pattern P (denom S r) (denom S r*q) q:=by
 obtain ⟨j,hj⟩:=f.pow
 unfold denom
 rw[f.len,hj,<-pow_mul,Nat.mul_comm,pow_mul]
 exact JqJ _ _ _ sq
theorem Frame.jet_pattern (f:Frame S P D h l p) (sl:ATk l) (i r:ℕ) (le:2^i<=r):
  Pattern P (denom S r) (oI S r (2^i)) (l^(2^i)):=by
 let V:=(S.e^(r-2^i))*p^(2^i)
 have eq:oI S r (2^i)=denom S r*l^(2^i)+V^S.ℓ:=by
  unfold oI denom V
  rw[f.eu,add_pow_char_pow _ _ 2,mul_pow,mul_add,mul_pow]
  congr 1
  .rw[mul_left_comm _ (l^(2^i)),<-pow_add,Nat.sub_add_cancel le,mul_comm]
  .rw[<-pow_mul S.e,<-pow_mul p,<-pow_mul S.e,<-pow_mul p,Nat.mul_comm S.ℓ,
    Nat.mul_comm S.ℓ]
 rw[eq]
 have zero:Pattern P (denom S r) (V^S.ℓ) 0:=by
  refine ⟨fun i _ ne=>False.elim (ne (coeff_zero _)),?_⟩
  intro k nk
  rw[coeff_zero,mul_zero]
  obtain ⟨j,hj⟩:=f.pow
  rw[f.len,hj]
  apply Cwx
  rw[DPM,f.len,<-hj]
  have div:P∣r*(P*S.e.natDegree):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact fun z=>nk ((Nat.dvd_add_right div).mp z)
 simpa only [add_zero] using (f.pattern (sl.ASe i) r).add zero
def Offset (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64→+*F)
  (w:List BF64) (v:ℕ):Prop:=
 ∃ q g:F[X],ABj S 0 (r*S.ℓ) 0 q/\
  Pattern P (denom S r) (denom S r*h+q) g/\AUS η 6 w g=1/\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64→+*F} {w:List BF64}
theorem Frame.start (f:Frame S P D h l p) (sh:ATk h)
  (hd:h.natDegree<=D) (id:AUS η 6 w h=1) (r:ℕ):Offset S P r h η w D:=by
 have z:ABj S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)
theorem Frame.reduce (f:Frame S P D h l p) (sl:ATk l) {T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i<=r)
  (drop:AUS η 6 w (l^(2^i))=0)
  (u:ℕ) (off:Offset S P r h η w v) (eq:v=2^i*T) (pos:0<v)
  (O1:∀ m:ℕ,u<m→m<v ->¬P∣m/\¬∃ j,m=2^j):
  Offset S P r h η w u:=by
 obtain ⟨q,g,z,pt,rd,d⟩:=off
 obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw[eq,f.jet_deg dt le]) pos O1
 let Q:=oI S r (2^i)
 refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
 .rw[<-add_assoc]
  exact pt.add ((f.jet_pattern sl i r le).scale a)
 .rw[BSA,rd,BQg,drop,mul_zero,add_zero]
 rw[<-add_assoc]
 exact da
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64→+*F} {w:List BF64}
theorem Frame.finish (f:Frame S P D h l p) {d c v:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (len:2^(6+w.length)<=P) (off:Offset S P r h η w v):
  ∃ T:ℕ,64<=T/\T<=v/\Offset S P r h η w T/\AXS S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=EWf S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[DPM,f.len,ed]
 have low:E.natDegree+64<=H.natDegree:=by
  by_contra! sm
  have eq:AUS η 6 w g=AUS η 6 w 0:=by
   apply B88
   intro i lo hi
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np:¬P∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.EYE _ np).symm.trans top
   rw[coeff_zero]
   exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,B4v] at eq
  exact one_ne_zero eq
 let T:=H.natDegree-E.natDegree
 have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
 have tlo:64<=T:=by omega
 have thi:T<=v:=by change H.natDegree<=E.natDegree+v at dg;omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
 have base:ABj S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have both:ABj S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,hd,ed,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[dl,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩
theorem Offset.skip {u v:ℕ} (a:Offset S P r h η w u) (k:ℕ) (lt:u<v)
  (O1:∀ i:ℕ,k< i→i<v ->¬P∣i/\¬∃ j,i=2^j):
  Offset S P r h η w k:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=a
 exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) O1⟩
theorem Ba1 (j n:ℕ) (lo:2^j<n) (hi:n<2^(j+1)):¬∃ k,n=2^k:=by
 rintro ⟨k,rfl⟩
 have hj:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lo
 have hk:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
section
def BFT:List BF64:=[1]
def Azr:List BF64:=[1,1]
def A6v:List BF64:=[HE 6,HE 7,1]
def Ayb:List BF64:=[HE 1904,HE 1548,HE 381,1]
def A3p:List BF64:=[HE 30419859456,HE 27809084160,HE 6135330512,HE 18316753,1]
def Awc:List BF64:=[HE 1533272304770073351,HE 103305291311649679,HE 7687011337457426497,HE 9192572503742112210,HE 78557346251526426,1]
def A0c:List BF64:=[HE 8082901515824908461,HE 8411361461811078654,HE 4147841926976322668,HE 16905172120623725193,HE 12735358925425854934,HE 7431262616447541857,1]
def A4V:List BF64:=[HE 4494045605308662029,HE 11520393538212395580,HE 7908486897267085457,HE 2695522778342234391,HE 3421031671028312427,HE 7409353084257561769,HE 11582385761670690676,1]
def A5y:List BF64:=[HE 11413142841845810823,HE 214351762891557437,HE 17873194558131495888,HE 11158350403482137945,HE 14162885527222807266,HE 3267973499480805527,HE 16203697497785486886,HE 17817230379496386145,1]
def A7i:List BF64:=[HE 10598090699975332290,HE 18105347969565202227,HE 17509450374764392125,HE 12578146936490840567,HE 10557364173708827712,HE 12715224032380860866,HE 10797328473612551284,HE 18141671682616421138,HE 8702438362868904798,1]
def AvD:List BF64:=[HE 14400603660733779718,HE 15362146307057933256,HE 15960362633929844119,HE 16040228642061596701,HE 15071195108749372719,HE 12677146134169291425,HE 1919572140671328393,HE 8508850989760165611,HE 315557079813518740,HE 509610092054269245,1]
def A4K:List BF64:=[HE 6369053641622060632,HE 12076952632995482150,HE 10024098003928391112,HE 9198098855339669744,HE 17881693255521803399,HE 13752391425422827994,HE 1856388926644683209,HE 9893039230869353376,HE 5343337307371983018,HE 13752591161681557222,HE 3010341583130146879,1]
def BHD:List BF64:=[HE 13958970840958324506,HE 14452343411207679282,HE 1959204006823611103,HE 10494381554299002972,HE 12806483002541497230,HE 1879742994708261775,HE 12957556927362029739,HE 7000665234330452377,HE 17189441355550034267,HE 11737275356417023374,HE 1773068058204240883,HE 12543973014194065087,1]
def A6c:List BF64:=[HE 2029616277824431285,HE 15689643881225539146,HE 5693517096329992207,HE 7443701055863270305,HE 2792350792995479463,HE 17212515186669583766,HE 18100193324887785935,HE 9150440186579064160,HE 16718203955466287220,HE 5322065399352068668,HE 18165438092400619020,HE 514332157307040168,HE 18080212903196492322,1]
def At5:List BF64:=[HE 14733230185044346327,HE 9655801833055180817,HE 10793861410544600966,HE 563004673113409588,HE 3541184719603316663,HE 6958121944987110674,HE 11115506028018300973,HE 12103947439220740029,HE 17437339266421696411,HE 3868916483673396240,HE 8651298458226624720,HE 5085166910206715989,HE 3963993546129209055,HE 8768890974736005777,1]
def BBw:List BF64:=[HE 3981269906402950602,HE 6410053944490618341,HE 3756163618189535549,HE 8238331442153114707,HE 6426672194077314177,HE 15859843038896686420,HE 8575714203647768437,HE 8812780527708696277,HE 11040849165795259729,HE 9558539547652589955,HE 3309819776168868271,HE 9697636618487748998,HE 5473749555007124937,HE 14659743886123414967,HE 10936374010307246512,1]
def A9I:List BF64:=[HE 16749715753108944004,HE 7125617587801640351,HE 10470140405725275376,HE 2429411310876277489,HE 13669941536187947646,HE 17381671625218640244,HE 3428628984698970299,HE 3687534137466113599,HE 10669170766275314514,HE 2272687231056014473,HE 2704617401529973092,HE 4579221471341015441,HE 5743121476547604,HE 3702636453839885914,HE 13275620472104040542,HE 8109391362595514283,1]
def BJ2:List BF64:=[HE 15656144350545587789,HE 13941439539260576331,HE 5002638415470945780,HE 1294058187733085994,HE 16726191700189487371,HE 1986420089198067905,HE 12414231945004860043,HE 14315113135104106232,HE 10297777631026187899,HE 3253808007357470316,HE 15303560412598935730,HE 2461910510120803523,HE 9140042731886671008,HE 6479340233378305162,HE 7132315237002585199,HE 8801369605752617435,HE 13811537341064712856,1]
def BEw:List BF64:=[HE 5963063623333559788,HE 16419245744866615015,HE 2313013035241500951,HE 13277580284254558291,HE 18434572360764374093,HE 4851981926986019926,HE 6119772294421630772,HE 3578271973692083124,HE 11614196720392925942,HE 8070376711067890422,HE 10529706033013838029,HE 6806336315821699219,HE 2562144756806975405,HE 5038068030390307200,HE 4164367719846564780,HE 14022333298062655364,HE 601331450684500834,HE 7452311602180708332,1]
def BHE:List BF64:=[HE 9188627696992468290,HE 15340223814845320457,HE 10834927838459367259,HE 17277953761293497953,HE 16529592719993706977,HE 9700299658588138421,HE 5565388708702808298,HE 10236433117890301738,HE 3869960354251434154,HE 1307621175569103373,HE 1408716655646801786,HE 5560503858298184282,HE 2392824774371622432,HE 10321889436833259699,HE 6961008085346700738,HE 6948250732538126480,HE 13069798061295336177,HE 8990707661381971966,HE 7807835037182997933,1]
def BNb:List BF64:=[HE 10185376044976570752,HE 9160941323006294454,HE 16547543400843088402,HE 106602000497913879,HE 14493706663989274147,HE 4102896597711767804,HE 9300223575920129591,HE 10819353238405902985,HE 13281543955164690844,HE 7975515722424030256,HE 17140831321725677954,HE 16279958584788430071,HE 132799513927117985,HE 8930460950034584093,HE 2427268304193400751,HE 18120898058865972733,HE 4317989963520185477,HE 12864693086808891101,HE 8730925590927394557,HE 8796516582619760833,1]
def Ai1:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149,HE 6281003321732852859,HE 92055202510182831,HE 14619036158785730155,HE 8715049325907750616,HE 16336333877416100037,HE 10046333881028348734,HE 15908475332331498620,HE 1673245721951494787,HE 8665242945492413732,HE 931014807260493374,HE 12405523380544489564,1]
theorem PeY:succ BFT (HE (2^0))=Azr:=by decide+kernel
theorem FLh:succ Azr (HE (2^1))=A6v:=by decide+kernel
theorem DQk:succ A6v (HE (2^2))=Ayb:=by decide+kernel
theorem PeZ:succ Ayb (HE (2^3))=A3p:=by decide+kernel
theorem Hg7:succ A3p (HE (2^4))=Awc:=by decide+kernel
theorem Pea:succ Awc (HE (2^5))=A0c:=by decide+kernel
theorem FLi:succ A0c (HE (2^6))=A4V:=by decide+kernel
theorem Peb:succ A4V (HE (2^7))=A5y:=by decide+kernel
theorem Hg8:succ A5y (HE (2^8))=A7i:=by decide+kernel
theorem Doy:succ A7i (HE (2^9))=AvD:=by decide+kernel
theorem FIH:succ AvD (HE (2^10))=A4K:=by decide+kernel
theorem O4V:succ A4K (HE (2^11))=BHD:=by decide+kernel
theorem Haz:succ BHD (HE (2^12))=A6c:=by decide+kernel
theorem O4W:succ A6c (HE (2^13))=At5:=by decide+kernel
theorem Ha0:succ At5 (HE (2^14))=BBw:=by decide+kernel
theorem O4X:succ BBw (HE (2^15))=A9I:=by decide+kernel
theorem Ha1:succ A9I (HE (2^16))=BJ2:=by decide+kernel
theorem O4Y:succ BJ2 (HE (2^17))=BEw:=by decide+kernel
theorem O4Z:succ BEw (HE (2^18))=BHE:=by decide+kernel
theorem O4a:succ BHE (HE (2^19))=BNb:=by decide+kernel
theorem O4b:succ BNb (HE (2^20))=Ai1:=by decide+kernel
theorem Dmq:BEy 21=Ai1:=by
 have zero:BEy 0=BFT:=rfl
 have p0:BEy 1=Azr:=by rw[BEy,zero,PeY]
 have p1:BEy 2=A6v:=by rw[BEy,p0,FLh]
 have p2:BEy 3=Ayb:=by rw[BEy,p1,DQk]
 have p3:BEy 4=A3p:=by rw[BEy,p2,PeZ]
 have p4:BEy 5=Awc:=by rw[BEy,p3,Hg7]
 have p5:BEy 6=A0c:=by rw[BEy,p4,Pea]
 have p6:BEy 7=A4V:=by rw[BEy,p5,FLi]
 have p7:BEy 8=A5y:=by rw[BEy,p6,Peb]
 have p8:BEy 9=A7i:=by rw[BEy,p7,Hg8]
 have p9:BEy 10=AvD:=by rw[BEy,p8,Doy]
 have Nh:BEy 11=A4K:=by rw[BEy,p9,FIH]
 have Ns:BEy 12=BHD:=by rw[BEy,Nh,O4V]
 have Tb:BEy 13=A6c:=by rw[BEy,Ns,Haz]
 have PE:BEy 14=At5:=by rw[BEy,Tb,O4W]
 have OY:BEy 15=BBw:=by rw[BEy,PE,Ha0]
 have NI:BEy 16=A9I:=by rw[BEy,OY,O4X]
 have Ox:BEy 17=BJ2:=by rw[BEy,NI,Ha1]
 have Oa:BEy 18=BEw:=by rw[BEy,Ox,O4Y]
 have oZ:BEy 19=BHE:=by rw[BEy,Oa,O4Z]
 have yS:BEy 20=BNb:=by rw[BEy,oZ,O4a]
 have kJ:BEy 21=Ai1:=by rw[BEy,yS,O4b]
 exact kJ
end
section
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def AHr:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983]
theorem uqC:AHr.length<=8+1/\ pI AHr 8 ≠ 0:=by decide+kernel
def AG6:List BF64:=[HE 7749400760350612682,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
theorem EOh:AG6.length<=12+1/\ pI AG6 12 ≠ 0:=by decide+kernel
private theorem lr:Ai1=plus AHr (shift 9 AG6):=by decide+kernel
theorem C6x:LY=linear emb AHr+(linear emb AG6)^(2^9):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,lr,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Lo" => (linear η AHr)
local notation "Hi" => (linear η AG6)
section
private def w7:List BF64:=[HE 3749696054181710260,HE 7573532065838105382,HE 12873321131225831073]
private theorem wH7:AUS η 6 w7 Hi=1:=by
 rw[ui0,show dot 6 w7 AG6=1 by decide+kernel,map_one]
private theorem Gfe:AUS η 6 w7 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 0 AHr)=0 by decide+kernel,map_zero]
private theorem IzL:AUS η 6 w7 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 1 AHr)=0 by decide+kernel,map_zero]
theorem SC2 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\(V<=1984\/2112<=V/\V<=3584)/\AXS S 1 (2*512) c (d+2*(512*d)) V:=by
 have hd:(Hi).natDegree<=4096:=ujC η AG6 12 (by decide)
 have st:=f.start (ueW η AG6) hd (wH7 η) 2
 have st1:=f.reduce (ueW η AHr) dt 1 (by decide)
  (IzL η) 3584 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 11 m (by omega) hi⟩)
 by_cases sm:Offset S 512 2 Hi η w7 2048
 .have st0:=f.reduce (ueW η AHr) dt 0 (by decide)
    (Gfe η) 1984 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,Ba1 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish ed cc pd (by decide) st1
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact sm (off.skip 2048 hV (by
  intro m lo hi
  exact ⟨by omega,Ba1 11 m lo (by omega)⟩))
theorem SC3 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64<=V/\V<=4032/\AXS S 1 (1*512) c (d+1*(512*d)) V:=by
 have hd:(Hi).natDegree<=4096:=ujC η AG6 12 (by decide)
 have st:=f.start (ueW η AG6) hd (wH7 η) 1
 have st0:=f.reduce (ueW η AHr) dt 0 (by decide)
  (Gfe η) 4032 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 11 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
end
section
private theorem j7 (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+256):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 255 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem jL (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+512):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=15:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem i9 (f:Frame S 512 4096 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=6)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem j3 (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=5)
  (dt:S.U.natDegree=512*S.e.natDegree+1536):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=13:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem j5 (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=6:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=SC2 η f rfl cc (by omega) dt
 apply oD u v w 1 1 1 63 6 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem j6 (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=4)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=12:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 8 1 0 2047 17 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem j8 (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=3)
  (dt:S.U.natDegree=512*S.e.natDegree+2560):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=11:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem j9 (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=2)
  (dt:S.U.natDegree=512*S.e.natDegree+3072):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 1023 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem jG (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+3584):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=9:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 2 0 511 5 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem jK (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=0)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=SC3 η f rfl cc (by omega) dt
 apply oD u v w 1 0 1 63 3 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
theorem LWE (f:Frame S 512 4096 Hi Lo p) (le:S.U.natDegree<=4096):
  Cut S (430+59*S.U.natDegree/100):=by
 by_cases sm:S.U.natDegree<=1024
 .exact f.direct _ (by omega)
 have:=f.top
 have options:S.U.natDegree=512*S.e.natDegree+256 \/
   S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024 \/
   S.U.natDegree=512*S.e.natDegree+1536\/S.U.natDegree=512*S.e.natDegree+2048 \/
   S.U.natDegree=512*S.e.natDegree+2560\/S.U.natDegree=512*S.e.natDegree+3072 \/
   S.U.natDegree=512*S.e.natDegree+3584\/S.U.natDegree=512*S.e.natDegree+4096:=by omega
 rcases options with a|a|a|a|a|a|a|a|a
 .exact j7 η f (by omega) (by omega) a
 .exact jL η f (by omega) (by omega) a
 .exact i9 η f (by omega) (by omega) a
 .exact j3 η f (by omega) (by omega) a
 .by_cases s:S.e.natDegree<=1
  .exact j5 η f (by omega) s a
  exact j6 η f (by omega) (by omega) a
 .exact j8 η f (by omega) (by omega) a
 .exact j9 η f (by omega) (by omega) a
 .exact jG η f (by omega) (by omega) a
 .exact jK η f (by omega) (by omega) a
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def Abc:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149]
theorem u4D:Abc.length<=9+1/\ pI Abc 9 ≠ 0:=by decide+kernel
def AcN:List BF64:=[HE 1462363865569063631,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,1]
theorem GBP:AcN.length<=11+1/\ pI AcN 11 ≠ 0:=by decide+kernel
private theorem lv:Ai1=plus Abc (shift 10 AcN):=by decide+kernel
theorem GZH:LY=linear emb Abc+(linear emb AcN)^(2^10):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,lv,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def O0:List BF64:=[HE 8023611419828257198,HE 15496331426493277230,HE 3983138598748324736,HE 6486432394599536975,HE 7871826886595794322,HE 11434050849481393488,HE 5218785821797915994,HE 2019656138857911864,HE 17792075274585515218,HE 13793397697191645284,HE 10992138083848580492]
private theorem ju:combine 2 (HE 7964994287021530980) (HE 1) AcN Abc=O0++List.replicate 1 0:=by decide+kernel
private def O2:List BF64:=[HE 12022342012464679240,HE 3765246438564583022,HE 15352514495927204067,HE 15018607495016361476,HE 4316056968003480980,HE 2105357866329667394,HE 11821592617826972818,HE 8763763656291616426,HE 12753455511853641064,HE 13760659346073318837]
private theorem jw:combine 1 (HE 3017810787958839846) (HE 10992138083848580492) O0 Abc=O2++List.replicate 1 0:=by decide+kernel
private def LI:List BF64:=[HE 4128696554269270443,HE 7590052013624395203,HE 10537631445549204516,HE 2941609828623046377,HE 10815574849598603700,HE 18169927409145729356,HE 912085976713925288,HE 12953070672295962556,HE 10744884571575548174]
private theorem kD:combine 0 (HE 2605943247650469149) (HE 13760659346073318837) O2 Abc=LI++List.replicate 1 0:=by decide+kernel
private def On:List BF64:=[HE 17188647120124396688,HE 10632282489427851250,HE 3248011118576074147,HE 4888932437793952061,HE 16743595707430102205,HE 17658036678046689017,HE 17647075755575459071,HE 16285932498608020570,HE 3319523978784946515]
private theorem kI:combine 1 (HE 10009827946220542674) (HE 2605943247650469149) Abc LI=On++List.replicate 1 0:=by decide+kernel
private def LL:List BF64:=[HE 15949665301812910135,HE 3000432471987933627,HE 11356663966671391539,HE 1582465423655504592,HE 6791359157839722048,HE 7705343393460247240,HE 12051245869137022003,HE 11359217903074289047]
private theorem kL:combine 0 (HE 10744884571575548174) (HE 3319523978784946515) On LI=LL++List.replicate 1 0:=by decide+kernel
private def P5:List BF64:=[HE 6819491549716131069,HE 10070703300913367536,HE 4368468906798146702,HE 4065998207801442327,HE 18275720375105606639,HE 2845992665956616826,HE 17127114482230487234,HE 1876056464561394485]
private theorem kN:combine 1 (HE 10122031133997695304) (HE 10744884571575548174) LI LL=P5++List.replicate 1 0:=by decide+kernel
private def LP:List BF64:=[HE 12839056104356600760,HE 10908093657149906051,HE 10376032488864909961,HE 2620809327457983611,HE 18233920251225247949,HE 8739544849991279248,HE 9786595720063876742]
private theorem kR:combine 0 (HE 11359217903074289047) (HE 1876056464561394485) P5 LL=LP++List.replicate 1 0:=by decide+kernel
private def P6:List BF64:=[HE 12432809054596804780,HE 9100057764649046225,HE 8256805808307213229,HE 13061864346856846895,HE 14099143315886345087,HE 914588275760052478,HE 9669685854822903759]
private theorem kT:combine 1 (HE 9625383184792504062) (HE 11359217903074289047) LL LP=P6++List.replicate 1 0:=by decide+kernel
private def LR:List BF64:=[HE 13801748990720369364,HE 4297119631513168677,HE 10545769709227160125,HE 12563064620466569479,HE 15752863082982948277,HE 8632100778682765713]
private theorem kV:combine 0 (HE 9786595720063876742) (HE 9669685854822903759) P6 LP=LR++List.replicate 1 0:=by decide+kernel
private def P7:List BF64:=[HE 10910479524536393740,HE 4793459548516920288,HE 13354401497797163743,HE 5241498871830019035,HE 6897897169987336301,HE 14787020356446964386]
private theorem kZ:combine 1 (HE 15187306392787442282) (HE 9786595720063876742) LP LR=P7++List.replicate 1 0:=by decide+kernel
private def M5:List BF64:=[HE 2501028789570862034,HE 2674003982718167412,HE 3208227921456640273,HE 13088710692950899953,HE 14549935952594245169]
private theorem jx:combine 0 (HE 8632100778682765713) (HE 14787020356446964386) P7 LR=M5++List.replicate 1 0:=by decide+kernel
private def Rh:List BF64:=[HE 13144800102089331637,HE 18233810364363002892,HE 15654731496920630250,HE 7557724841963083830,HE 4559679653912166718]
private theorem jz:combine 1 (HE 2578622705197232000) (HE 8632100778682765713) LR M5=Rh++List.replicate 1 0:=by decide+kernel
private def M8:List BF64:=[HE 888100081691402230,HE 2813316249346879487,HE 8647242299855350832,HE 8815311992271809434]
private theorem k3:combine 0 (HE 14549935952594245169) (HE 4559679653912166718) Rh M5=M8++List.replicate 1 0:=by decide+kernel
private def Rt:List BF64:=[HE 17639392443120136301,HE 7224237615377642936,HE 806393936271093262,HE 1004256705034496717]
private theorem k5:combine 1 (HE 14260907265476560436) (HE 14549935952594245169) M5 M8=Rt++List.replicate 1 0:=by decide+kernel
private def M9:List BF64:=[HE 5626162222149090274,HE 9540581887635332402,HE 18041708073999792425]
private theorem k6:combine 0 (HE 8815311992271809434) (HE 1004256705034496717) Rt M8=M9++List.replicate 1 0:=by decide+kernel
private def Rv:List BF64:=[HE 12272960722946890389,HE 13569568603755116699,HE 7099362576155548104]
private theorem k7:combine 1 (HE 1512607261676870087) (HE 8815311992271809434) M8 M9=Rv++List.replicate 1 0:=by decide+kernel
private def Mc:List BF64:=[HE 16828226572472113083,HE 15132544855476990307]
private theorem k8:combine 0 (HE 18041708073999792425) (HE 7099362576155548104) Rv M9=Mc++List.replicate 1 0:=by decide+kernel
private def S0:List BF64:=[HE 953252214942775579,HE 13653576612002085950]
private theorem k9:combine 1 (HE 4208632859304114264) (HE 18041708073999792425) M9 Mc=S0++List.replicate 1 0:=by decide+kernel
private def Ub:List BF64:=[HE 1822571376588062092]
private theorem kC:combine 0 (HE 15132544855476990307) (HE 13653576612002085950) S0 Mc=Ub++List.replicate 1 0:=by decide+kernel
theorem MpM {E:Type*} [Field E] [CharP E 2] (ι:BF64→+*E)
  (x:E) (MZ:leval ι Abc x=0) (Zq:leval ι AcN x=0):x=0:=by
 have Xs:=Akr ι 2 1 (HE 7964994287021530980) (HE 1) O0 ju Zq MZ
 have Xv:=Akr ι 1 1 (HE 3017810787958839846) (HE 10992138083848580492) O2 jw Xs MZ
 have N6:=Akr ι 0 1 (HE 2605943247650469149) (HE 13760659346073318837) LI kD Xv MZ
 have Xx:=Akr ι 1 1 (HE 10009827946220542674) (HE 2605943247650469149) On kI MZ N6
 have N7:=Akr ι 0 1 (HE 10744884571575548174) (HE 3319523978784946515) LL kL Xx N6
 have Xy:=Akr ι 1 1 (HE 10122031133997695304) (HE 10744884571575548174) P5 kN N6 N7
 have N8:=Akr ι 0 1 (HE 11359217903074289047) (HE 1876056464561394485) LP kR Xy N7
 have Xz:=Akr ι 1 1 (HE 9625383184792504062) (HE 11359217903074289047) P6 kT N7 N8
 have N9:=Akr ι 0 1 (HE 9786595720063876742) (HE 9669685854822903759) LR kV Xz N8
 have Y5:=Akr ι 1 1 (HE 15187306392787442282) (HE 9786595720063876742) P7 kZ N8 N9
 have Mr:=Akr ι 0 1 (HE 8632100778682765713) (HE 14787020356446964386) M5 jx Y5 N9
 have V3:=Akr ι 1 1 (HE 2578622705197232000) (HE 8632100778682765713) Rh jz N9 Mr
 have Mx:=Akr ι 0 1 (HE 14549935952594245169) (HE 4559679653912166718) M8 k3 V3 Mr
 have Ve:=Akr ι 1 1 (HE 14260907265476560436) (HE 14549935952594245169) Rt k5 Mr Mx
 have N0:=Akr ι 0 1 (HE 8815311992271809434) (HE 1004256705034496717) M9 k6 Ve Mx
 have Vn:=Akr ι 1 1 (HE 1512607261676870087) (HE 8815311992271809434) Rv k7 Mx N0
 have To:=Akr ι 0 1 (HE 18041708073999792425) (HE 7099362576155548104) Mc k8 Vn N0
 have Vq:=Akr ι 1 1 (HE 4208632859304114264) (HE 18041708073999792425) S0 k9 N0 To
 have Tq:=Akr ι 0 1 (HE 15132544855476990307) (HE 13653576612002085950) Ub kC Vq To
 have nz:ι (HE 1822571376588062092)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (HE 1822571376588062092)*x+0=0 at Tq
 exact (mul_eq_zero.mp (by simpa using Tq:ι (HE 1822571376588062092)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Lo" => (linear η Abc)
local notation "Hi" => (linear η AcN)
private def w8:List BF64:=[HE 8579163616932992086,HE 14201539980197455030,HE 380895073862046077,HE 15005724791827166294]
private theorem Ud:AUS η 6 w8 Hi=1:=by
 rw[ui0,show dot 6 w8 AcN=1 by decide+kernel,map_one]
private theorem UN:AUS η 6 w8 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 0 Abc)=0 by decide+kernel,map_zero]
private theorem UR:AUS η 6 w8 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 1 Abc)=0 by decide+kernel,map_zero]
private theorem i3:AUS η 6 w8 (Lo^(2^2))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 2 Abc)=0 by decide+kernel,map_zero]
theorem Mx5 (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):
  ∃ V:ℕ,64<=V/\V<=448/\AXS S 1 (4*1024) c (d+4*(1024*d)) V:=by
 have hd:(Hi).natDegree<=2048:=ujC η AcN 11 (by decide)
 have st:=f.start (ueW η AcN) hd (Ud η) 4
 have st2:=f.reduce (ueW η Abc) dt 2 (by decide)
  (i3 η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 10 m (by omega) hi⟩)
 have st1:=f.reduce (ueW η Abc) dt 1 (by decide)
  (UR η) 512 st2 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 9 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η Abc) dt 0 (by decide)
  (UN η) 256 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 8 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
theorem SC4 (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=960/\AXS S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(Hi).natDegree<=2048:=ujC η AcN 11 (by decide)
 have st:=f.start (ueW η AcN) hd (Ud η) 2
 have st1:=f.reduce (ueW η Abc) dt 1 (by decide)
  (UR η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 10 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η Abc) dt 0 (by decide)
  (UN η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
end
section
local notation "Ix" => Fin 4 ⊕ Fin 3
private def K5:Ix->List BF64:=
 Sum.elim ![[HE 3588624828873588184,HE 5169134972333140334,HE 16971389588830080728,HE 11792631485743486955,HE 10386046512210650852,HE 14995553081382800438,HE 17800498664020636800],[HE 13767561714091501299,HE 14768566523668399931,HE 2893516192924277633,HE 6311834781500111559,HE 15623191972071181581,HE 17971181085661819073,HE 11520655424634289050],[HE 14872057499024389787,HE 1024833062310412998,HE 3140663442048161407,HE 10160225335214557839,HE 4734591189661903525,HE 5352982608075774690,HE 15020282345682843249],[HE 14218218244273931882,HE 14052713436980921650,HE 6817704813838100578,HE 17894702517007483437,HE 4119777309342711676,HE 9879751955386482975,HE 15704366526159270244]] ![[HE 7267308637626284011,HE 13260422829945667220,HE 8710237627475597,HE 5538646643823027305,HE 5305620909273797320,HE 16525301714034602818,HE 17362734454545539582],[HE 6449247061280614815,HE 5656250260250526002,HE 2728594588782144646,HE 6462756218582892302,HE 16559308753804588182,HE 1107523507961879035,HE 17352033092534914529],[HE 5468574900411099338,HE 8972921183576353376,HE 13778192495888343646,HE 10115447652774329872,HE 7962445016656765021,HE 17672100388916833072,HE 10032844236630593256]]
private def kq:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149]
private theorem K8:ABT 3 2 Abc AcN (Sum.inl 0)=kq:=by
 decide+kernel
private def ks:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846]
private theorem K9:ABT 3 2 Abc AcN (Sum.inl 1)=ks:=by
 decide+kernel
private def ku:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235,HE 7964994287021530980]
private theorem Kj:ABT 3 2 Abc AcN (Sum.inl 2)=ku:=by
 decide+kernel
private def kv:List BF64:=[0,0,0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329,HE 6907510793186970840,HE 11195828344439769511]
private theorem L5:ABT 3 2 Abc AcN (Sum.inl 3)=kv:=by
 decide+kernel
private def kx:List BF64:=[HE 1462363865569063631,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,1]
private theorem L6:ABT 3 2 Abc AcN (Sum.inr 0)=kx:=by
 decide+kernel
private def ky:List BF64:=[0,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem L7:ABT 3 2 Abc AcN (Sum.inr 1)=ky:=by
 decide+kernel
private def kz:List BF64:=[0,0,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,1]
private theorem L8:ABT 3 2 Abc AcN (Sum.inr 2)=kz:=by
 decide+kernel
private theorem l3:∀ t:Ix,
  dot 3 (K5 (Sum.inl 0)) (ABT 3 2 Abc AcN t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l4:∀ t:Ix,
  dot 3 (K5 (Sum.inl 1)) (ABT 3 2 Abc AcN t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l5:∀ t:Ix,
  dot 3 (K5 (Sum.inl 2)) (ABT 3 2 Abc AcN t)=if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l6:∀ t:Ix,
  dot 3 (K5 (Sum.inl 3)) (ABT 3 2 Abc AcN t)=if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l7:∀ t:Ix,
  dot 3 (K5 (Sum.inr 0)) (ABT 3 2 Abc AcN t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l8:∀ t:Ix,
  dot 3 (K5 (Sum.inr 1)) (ABT 3 2 Abc AcN t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
private theorem l9:∀ t:Ix,
  dot 3 (K5 (Sum.inr 2)) (ABT 3 2 Abc AcN t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem O3o (η:BF64→+*F)
  (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 128:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η Abc AcN 3 2 7 6 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) K5
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact l3
 .exact l4
 .exact l5
 .exact l6
 .exact l7
 .exact l8
 .exact l9
end
section
local notation "Ix" => Fin 2 ⊕ Fin 2
private def uvg:Ix->List BF64:=
 Sum.elim ![[HE 17667960874858998651,HE 10222163192008529290,HE 566900593965011653,HE 12335971137544215713],[HE 7595817283527586272,HE 5305454126669465531,HE 14476824895346066785,HE 17300480422021242606]] ![[HE 8827010858862947841,HE 14673720135696365510,HE 221557620987993063,HE 17666297574205994482],[HE 4004104384764102944,HE 447037324403372686,HE 15623481589688944599,HE 11798349003050982099]]
private def JjE:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149]
private theorem uxy:ABT 1 1 Abc AcN (Sum.inl 0)=JjE:=by
 decide+kernel
private def JjF:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846]
private theorem uxz:ABT 1 1 Abc AcN (Sum.inl 1)=JjF:=by
 decide+kernel
private def JjG:List BF64:=[HE 1462363865569063631,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,1]
private theorem ux1:ABT 1 1 Abc AcN (Sum.inr 0)=JjG:=by
 decide+kernel
private def JjH:List BF64:=[0,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem ux2:ABT 1 1 Abc AcN (Sum.inr 1)=JjH:=by
 decide+kernel
private theorem lD:∀ t:Ix,
  dot 3 (uvg (Sum.inl 0)) (ABT 1 1 Abc AcN t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
private theorem lP:∀ t:Ix,
  dot 3 (uvg (Sum.inl 1)) (ABT 1 1 Abc AcN t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
private theorem lQ:∀ t:Ix,
  dot 3 (uvg (Sum.inr 0)) (ABT 1 1 Abc AcN t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
private theorem lT:∀ t:Ix,
  dot 3 (uvg (Sum.inr 1)) (ABT 1 1 Abc AcN t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem Haq (η:BF64→+*F)
  (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 512:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η Abc AcN 1 1 9 3 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact lD
 .exact lP
 .exact lQ
 .exact lT
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Lo" => (linear η Abc)
local notation "Hi" => (linear η AcN)
private theorem ja (f:Frame S 1024 2048 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 480:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=Mx5 η f rfl cc (by omega) dt
 apply oD u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem jN (f:Frame S 1024 2048 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):Cut S 880:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=SC4 η f rfl cc (by omega) dt
 apply oD u v w 6 1 1 63 21 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem jc (f:Frame S 1024 2048 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=2)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 1600:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
theorem Rjp (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=1536):
  S.e.natDegree=1/\Cut S 480:=by
 have:=f.top
 exact ⟨by omega,ja η f (by omega) (by omega) (by omega)⟩
theorem Rjq (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2048):
  Cut S 880:=by
 have:=f.top
 by_cases ed:S.e.natDegree=0
 .obtain ⟨r,hr,q,hq,dq,uq⟩:=Haq η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 exact jN η f (by omega) (by omega) (by omega)
theorem Rjr (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2560):
  S.e.natDegree=2/\Cut S 1600:=by
 have:=f.top
 exact ⟨by omega,jc η f (by omega) (by omega) (by omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def AqA:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149,HE 6281003321732852859]
theorem u4E:AqA.length<=10+1/\ pI AqA 10 ≠ 0:=by decide+kernel
def A9F:List BF64:=[HE 12238678262416052052,HE 4434217453538490520,HE 14863800344385871798,HE 831718630394178969,HE 15588305590881227224,HE 14402229958428825785,HE 6916148002011163310,HE 13931752214822562026,HE 868989363384747198,HE 6105703808822424813,1]
theorem Mwf:A9F.length<=10+1/\ pI A9F 10 ≠ 0:=by decide+kernel
private theorem ly:Ai1=plus AqA (shift 11 A9F):=by decide+kernel
theorem EsI:LY=linear emb AqA+(linear emb A9F)^(2^11):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,ly,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def Lg:List BF64:=[HE 2965773271857134808,HE 14830113658102449335,HE 12606144044349538219,HE 2712140143000951831,HE 2108085534447500666,HE 1630042510800448314,HE 14607096675300502726,HE 13275755839452550174,HE 9674186458234542773,HE 691425109751840650]
private theorem ka:combine 0 (HE 1) (HE 6281003321732852859) AqA A9F=Lg++List.replicate 1 0:=by decide+kernel
private def P8:List BF64:=[HE 7307143293663004981,HE 7105805389691805290,HE 6514088910426802306,HE 7197470772878239397,HE 861634525883846288,HE 15916180157988488735,HE 6905726152392137968,HE 11267931178360231890,HE 13521812639405465738,HE 220147927177851869]
private theorem kb:combine 1 (HE 1713792852205732255) (HE 1) A9F Lg=P8++List.replicate 1 0:=by decide+kernel
private def Ln:List BF64:=[HE 1785617501181738903,HE 13676263059114838872,HE 6865434754346576542,HE 2389757986099227857,HE 1752844305918105884,HE 16056616114052474204,HE 11585142686349236821,HE 8610402902070441427,HE 7890738044964678128]
private theorem je:combine 0 (HE 691425109751840650) (HE 220147927177851869) P8 Lg=Ln++List.replicate 1 0:=by decide+kernel
private def P9:List BF64:=[HE 12226903896416323452,HE 1474860960539756038,HE 5768251947934443385,HE 12434189975423793023,HE 14227917651694626521,HE 8470220325428030318,HE 4338818468214176329,HE 11745472029752806788,HE 1219850321375011152]
private theorem jg:combine 1 (HE 10316779212622565888) (HE 691425109751840650) Lg Ln=P9++List.replicate 1 0:=by decide+kernel
private def Lq:List BF64:=[HE 9418010224409656415,HE 6404399481846976596,HE 564500628036442211,HE 743193162620424934,HE 1497707363749635803,HE 9460154631327207693,HE 13513560034197502630,HE 1960824430895488031]
private theorem ji:combine 0 (HE 7890738044964678128) (HE 1219850321375011152) P9 Ln=Lq++List.replicate 1 0:=by decide+kernel
private def PL:List BF64:=[HE 7497270058157863169,HE 11044471928887824433,HE 17611631469186519766,HE 12066954745656925518,HE 7649765125415404295,HE 7539467041866300452,HE 8035592701853088110,HE 6265438011573304803]
private theorem jk:combine 1 (HE 910679886473386569) (HE 7890738044964678128) Ln Lq=PL++List.replicate 1 0:=by decide+kernel
private def Ls:List BF64:=[HE 14805272353900408291,HE 18076587587216356645,HE 6212690559099778231,HE 18165413866649673988,HE 12465904285986308230,HE 6488676879232731657,HE 8240350888729775909]
private theorem jm:combine 0 (HE 1960824430895488031) (HE 6265438011573304803) PL Lq=Ls++List.replicate 1 0:=by decide+kernel
private def PR:List BF64:=[HE 16561938817300853980,HE 17681459531857374416,HE 1508554312156633966,HE 12403820142883875173,HE 4634560048902495972,HE 569965304544568229,HE 1409171011294041334]
private theorem jo:combine 1 (HE 15431791595302929873) (HE 1960824430895488031) Lq Ls=PR++List.replicate 1 0:=by decide+kernel
private def Lw:List BF64:=[HE 6249536208465074482,HE 2574930715770534891,HE 2905060640112949032,HE 12355839393655241265,HE 7120077787431099554,HE 14552022480054234689]
private theorem jr:combine 0 (HE 8240350888729775909) (HE 1409171011294041334) PR Ls=Lw++List.replicate 1 0:=by decide+kernel
private def Pe:List BF64:=[HE 18445903206925522242,HE 6234328089313907708,HE 13892435383972697731,HE 12861548722630080912,HE 5358378000069767068,HE 15836903093216871350]
private theorem jt:combine 1 (HE 7172267687691861376) (HE 8240350888729775909) Ls Lw=Pe++List.replicate 1 0:=by decide+kernel
private def MM:List BF64:=[HE 12251189478430828110,HE 15426796557816416838,HE 17480541990261011346,HE 13986333792522895866,HE 16906520933885926697]
private theorem kc:combine 0 (HE 14552022480054234689) (HE 15836903093216871350) Pe Lw=MM++List.replicate 1 0:=by decide+kernel
private def S3:List BF64:=[HE 8535318232991447808,HE 16945944345490180330,HE 11658309189397244684,HE 12784318005623762449,HE 18045020719206333081]
private theorem ke:combine 1 (HE 5760096507350381276) (HE 14552022480054234689) Lw MM=S3++List.replicate 1 0:=by decide+kernel
private def MN:List BF64:=[HE 4577298388677180461,HE 2343700539160288886,HE 16250426868668838426,HE 784415428903883654]
private theorem kf:combine 0 (HE 16906520933885926697) (HE 18045020719206333081) S3 MM=MN++List.replicate 1 0:=by decide+kernel
private def S5:List BF64:=[HE 1692451486753775515,HE 789812220999699654,HE 1999733221244657085,HE 2978791575670816178]
private theorem kg:combine 1 (HE 268835537142999935) (HE 16906520933885926697) MM MN=S5++List.replicate 1 0:=by decide+kernel
private def MP:List BF64:=[HE 16714354959114734705,HE 16086910534340012868,HE 18348015003172011475]
private theorem ki:combine 0 (HE 784415428903883654) (HE 2978791575670816178) S5 MN=MP++List.replicate 1 0:=by decide+kernel
private def SE:List BF64:=[HE 7831862427628910605,HE 5829546871537053190,HE 12040540191351600240]
private theorem kj:combine 1 (HE 6128252710871140952) (HE 784415428903883654) MN MP=SE++List.replicate 1 0:=by decide+kernel
private def Md:List BF64:=[HE 1163599402546677471,HE 13228325527750462454]
private theorem kk:combine 0 (HE 18348015003172011475) (HE 12040540191351600240) SE MP=Md++List.replicate 1 0:=by decide+kernel
private def SF:List BF64:=[HE 2570078555882365100,HE 15666807891620373542]
private theorem ko:combine 1 (HE 13246646581563053305) (HE 18348015003172011475) MP Md=SF++List.replicate 1 0:=by decide+kernel
private def Uc:List BF64:=[HE 1764378676776814964]
private theorem kp:combine 0 (HE 13228325527750462454) (HE 15666807891620373542) SF Md=Uc++List.replicate 1 0:=by decide+kernel
theorem MpN {E:Type*} [Field E] [CharP E 2] (ι:BF64→+*E)
  (x:E) (i4:leval ι AqA x=0) (U6:leval ι A9F x=0):x=0:=by
 have NL:=Akr ι 0 1 (HE 1) (HE 6281003321732852859) Lg ka i4 U6
 have Y6:=Akr ι 1 1 (HE 1713792852205732255) (HE 1) P8 kb U6 NL
 have Nn:=Akr ι 0 1 (HE 691425109751840650) (HE 220147927177851869) Ln je Y6 NL
 have Y7:=Akr ι 1 1 (HE 10316779212622565888) (HE 691425109751840650) P9 jg NL Nn
 have Nr:=Akr ι 0 1 (HE 7890738044964678128) (HE 1219850321375011152) Lq ji Y7 Nn
 have YD:=Akr ι 1 1 (HE 910679886473386569) (HE 7890738044964678128) PL jk Nn Nr
 have Nt:=Akr ι 0 1 (HE 1960824430895488031) (HE 6265438011573304803) Ls jm YD Nr
 have YE:=Akr ι 1 1 (HE 15431791595302929873) (HE 1960824430895488031) PR jo Nr Nt
 have Nz:=Akr ι 0 1 (HE 8240350888729775909) (HE 1409171011294041334) Lw jr YE Nt
 have YN:=Akr ι 1 1 (HE 7172267687691861376) (HE 8240350888729775909) Pe jt Nt Nz
 have N1:=Akr ι 0 1 (HE 14552022480054234689) (HE 15836903093216871350) MM kc YN Nz
 have Vv:=Akr ι 1 1 (HE 5760096507350381276) (HE 14552022480054234689) S3 ke Nz N1
 have N2:=Akr ι 0 1 (HE 16906520933885926697) (HE 18045020719206333081) MN kf Vv N1
 have W1:=Akr ι 1 1 (HE 268835537142999935) (HE 16906520933885926697) S5 kg N1 N2
 have N4:=Akr ι 0 1 (HE 784415428903883654) (HE 2978791575670816178) MP ki W1 N2
 have W2:=Akr ι 1 1 (HE 6128252710871140952) (HE 784415428903883654) SE kj N2 N4
 have Tu:=Akr ι 0 1 (HE 18348015003172011475) (HE 12040540191351600240) Md kk W2 N4
 have WC:=Akr ι 1 1 (HE 13246646581563053305) (HE 18348015003172011475) SF ko N4 Tu
 have U1:=Akr ι 0 1 (HE 13228325527750462454) (HE 15666807891620373542) Uc kp WC Tu
 have nz:ι (HE 1764378676776814964)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (HE 1764378676776814964)*x+0=0 at U1
 exact (mul_eq_zero.mp (by simpa using U1:ι (HE 1764378676776814964)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
local notation "Ix" => Fin 2 ⊕ Fin 3
private def utZ:Ix->List BF64:=
 Sum.elim ![[HE 14943414790241983043,HE 9678200114328713996,HE 12165346537347089041,HE 13517365985709969938,HE 7594455597225043027],[HE 8078993282897727215,HE 10304786536638588792,HE 4714285595706218962,HE 9281303366966958590,HE 12388728238473782000]] ![[HE 14925935544483551346,HE 17416631816040880364,HE 16526701197067976076,HE 298331657196516569,HE 11144918135274077190],[HE 14086827018131592007,HE 16607943474620175258,HE 13396899446897285682,HE 15871985637246531712,HE 1255416619765575848],[HE 15192246823412035097,HE 1517506637905838187,HE 3625338510154865795,HE 8633734311472575656,HE 18313121798313150136]]
private def JjI:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149,HE 6281003321732852859]
private theorem uvY:ABT 1 2 AqA A9F (Sum.inl 0)=JjI:=by
 decide+kernel
private def JjJ:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846,HE 12666161745327777090]
private theorem uvZ:ABT 1 2 AqA A9F (Sum.inl 1)=JjJ:=by
 decide+kernel
private def JjK:List BF64:=[HE 12238678262416052052,HE 4434217453538490520,HE 14863800344385871798,HE 831718630394178969,HE 15588305590881227224,HE 14402229958428825785,HE 6916148002011163310,HE 13931752214822562026,HE 868989363384747198,HE 6105703808822424813,1]
private theorem uva:ABT 1 2 AqA A9F (Sum.inr 0)=JjK:=by
 decide+kernel
private def JjL:List BF64:=[0,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,1]
private theorem uvb:ABT 1 2 AqA A9F (Sum.inr 1)=JjL:=by
 decide+kernel
private def JjM:List BF64:=[0,0,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem uvc:ABT 1 2 AqA A9F (Sum.inr 2)=JjM:=by
 decide+kernel
private theorem lW:∀ t:Ix,
  dot 3 (utZ (Sum.inl 0)) (ABT 1 2 AqA A9F t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
private theorem la:∀ t:Ix,
  dot 3 (utZ (Sum.inl 1)) (ABT 1 2 AqA A9F t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
private theorem lf:∀ t:Ix,
  dot 3 (utZ (Sum.inr 0)) (ABT 1 2 AqA A9F t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
private theorem li:∀ t:Ix,
  dot 3 (utZ (Sum.inr 1)) (ABT 1 2 AqA A9F t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
private theorem lj:∀ t:Ix,
  dot 3 (utZ (Sum.inr 2)) (ABT 1 2 AqA A9F t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem Imf (η:BF64→+*F)
  (f:Frame S 2048 1024 (linear η A9F) (linear η AqA) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 256:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η AqA A9F 1 2 8 4 3 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact lW
 .exact la
 .exact lf
 .exact li
 .exact lj
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitGroupOfTerminalJetRank9144

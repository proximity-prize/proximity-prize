import ProximityPrize.SubmissionBinaryLower.Place53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
def Mode53.bare (m:Mode53) (b:ℤ):ℤ :=
 match m with
 | .g | .f => min 0 b
 | _ => 0
def Mode53.book (m:Mode53) (H G z b ν S:ℤ) : Prop :=
 match m with
 | .g => FifthJet.Trial.Table45 (G/H) (z/H) b ν S
 | .f => FifthJet.Trial.TableC47 (G/H) (z/H) b ν S
 | .even => False
 | _ => Info m.spec (G/H) b ν S z
theorem Mode53.book.info {m:Mode53} {H G z b ν S:ℤ}
  (a:m.book H G z b ν S) (mg:1≤G/H) (bp:0≤b) (np:0≤ν):
  ∃z0:ℤ,Info m.spec (G/H) b ν S z0:=by
 cases m with
 | g=>exact ⟨_,gInfo45 mg bp np a⟩
 | f=>exact ⟨_,pInfo45 mg bp np a⟩
 | p|a=>exact ⟨z,a⟩
 | even=>exact False.elim a
variable {m:Mode53} {H G z b h S L k r w a i t:ℤ}
theorem Mode53.book.zero (book:m.book H 0 z b (m.bare b) S)
  (hH:16≤H) (hz:0≤z) (hzdiv:H∣z) (hb:H*b=4*(z+t)) (hl:b%2=0→0≤L)
  (hx:4∣b→0≤h) (pole:m=.p ∨ m=.a → b= -1 → -1≤h):
  m.zero H t z L (H*h) (H*S):= by
 cases m with
 | g=>exact zero45 t hH hz hzdiv hb hl hx book
 | f=>exact zeroP45 t hH hz hzdiv hb hl hx book
 | p=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inl rfl)) book
 | a=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inr rfl)) book
 | even=>exact False.elim book
theorem Mode53.book.far (book:m.book H G z b (m.bare b) S)
  (hH:16≤H) (hb:H*b=4*(k-r+w)) (mg:1≤G/H)
  (hx:G=H→0<b→b%4=1→0≤h)
  (neg:m=.f → k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w):
  m.far H (k-r+w) G a k r w i (H*h) (H*S):=by
 cases m with
 | g=>
  refine ⟨far45 hH hb mg book,?_⟩
  intro eq one
  have eb:b=1:=mul_left_cancel₀ (show H≠0 by omega) (by rw [hb,one,mul_one])
  exact mul_nonneg (by omega) (hx eq (by omega) (by omega))
 | f=>exact ⟨farP45 hH hb mg book,neg rfl⟩
 | p|a=>exact farCost (K:=k) (w:=w) (r:=r) hH hb book
 | even=>exact False.elim book
private theorem seven53 (book:m.book H G z b (m.bare b) S) (hH:16≤H) (hb:H*b=4*t)
  (eq:G=H) (seven:7*H≤4*t):
  (4*t=7*H ∧ -(match m with | .g=>8 | .f=>9 | _=>6)*H≤H*S) ∨ 8*H≤4*t:=by
 have bg:7≤ b:=by by_contra! h';nlinarith only [hb,h',hH,seven]
 rcases eq_or_lt_of_le bg with b7|b8
 ·have hp:G/H=1:=by rw [eq,Int.ediv_self (by omega:H≠0)]
  refine .inl ⟨by rw [←b7] at hb;omega,?_⟩
  have val: -(match m with | .g=>8 | .f=>9 | _=>6)≤S:=by
   cases m with
   | g=>
    change FifthJet.Trial.Table45 _ _ _ _ _ at book
    exact (book.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   | f=>
    change FifthJet.Trial.TableC47 _ _ _ _ _ at book
    exact (book.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   | p=> exact (show Info Mode53.p.spec _ _ _ _ _ from book).m7 hp bg
   | a=> exact (show Info Mode53.a.spec _ _ _ _ _ from book).m7 hp bg
   | even=>exact False.elim book
  exact (mul_le_mul_of_nonneg_right val (show 0≤H by omega)).trans_eq (mul_comm _ _)
 exact .inr (by nlinarith only [hb,hH,show 8≤b by omega])
theorem Mode53.book.main (book:m.book H G z b (m.bare b) S)
  (hH:16≤H) (hb:H*b=4*t) (mg:1≤G/H) (ht:0≤t)
  (hL0:b%2=0→0≤L) (hh4:4∣b→ -1≤h) (hh1:G=H→0<b→b%4=1→0≤h):
  m.main H t G L (H*h) (H*S) := by
 have tm:=costMainMult37 hH hb hL0 hh4
 have bt:0≤b:=by by_contra! h';nlinarith only [hb,ht,h',hH]
 have z0:m.bare b=0:=by cases m <;> simp [Mode53.bare,min_eq_left bt]
 obtain ⟨_,lp⟩:=(show m.book H G z b 0 S from z0 ▸ book).info mg bt le_rfl
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  by cases m <;> exact seven53 book hH hb⟩
 intro ge
 have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only [lp.mult mt bt,hH]
theorem fourD53 (hz:H∣z) (hb:H*b=4*(z+k-r+w)) : H∣4*(k-r+w):=by
 obtain ⟨s,rfl⟩:=hz
 exact ⟨b-4*s,by linarith only [hb]⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

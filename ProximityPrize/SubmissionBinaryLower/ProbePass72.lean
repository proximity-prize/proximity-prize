import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem stepTriangle78 {d U:ℕ} (u:Axis S 0 256 0 d 8192) (v:Axis S 1 256 70 d U)
 (pad:Offers S 1 0 70 0)
 (n k M j q:ℕ) (t:8192=2^j*(k+1)) (t':U=q*(k+1)) (odd:Odd q) (small:n<2^j)
 (un:U≤8192) (rl:256≤S.ℓ) (high:88*(d+8192)+k<(M+1)*256)
 (count:(n*70+k+1)*256<(∑ l:Fin (n+1), (89-l.val)*(k+1))):Cut S M:=by
 let I:=Σ l:Fin (n+1),Fin (89-l.val) × Fin (k+1)
 let T (z:I):=88*d+(z.2.1.val*8192+z.1.val*U+z.2.2.val)
 have supply (z:I):Offers S n (88*256) (n*70+k) (T z):=by
  obtain ⟨l,i,x⟩:=z
  have h₁:=u.mix (88-l.val) ⟨i.val,by omega⟩
  have h₂:=v.2.pow l.val
  have h₃:=pad.pow (n-l.val)
  have h:=(((h₁.mul h₂).mul h₃).shift x.val)
  have hl:l.val≤88:=by have hi:=i.isLt;omega
  have e:(88-l.val)*d+l.val*d=88*d:=by rw[←Nat.add_mul,Nat.sub_add_cancel hl]
  simp only [mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only [T]
  convert h.raise (c':=n*70+k) (by omega) using 1 <;> omega
 apply schedule T supply 256 M (by decide) rl
 ·rintro ⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only [T] at eq
  replace eq:=Nat.add_left_cancel eq
  rw[t,t',←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,←add_mul,←add_mul] at eq
  have ex:=congrArg (fun b:ℕ=>b%(k+1)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
  rw[ex] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
  have code:l.val*q ≡ l'.val*q [MOD 2^j]:=by
   have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
   rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
   exact e
  have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
  have he : l=l':=Fin.ext ll
  subst l'
  have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro ⟨l,i,x⟩
  dsimp only [T]
  have h:=Nat.mul_le_mul_left l.val un
  omega
 ·simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
theorem pr32Tri78 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree≤70)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((88*S.U.natDegree+2047)/256):=by
 obtain ⟨_,u⟩:=axes72 f hd 32 70 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree≤(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 70 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 obtain ⟨p1,_⟩:=f.u4e hd (by decide) 70 (by omega)
 have pad:Offers S 1 0 70 0:=⟨1,one_ne_zero,natDegree_one,p1⟩
 by_cases g:¬2∣r
 ·exact stepTriangle78 u v pad 18 255 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases g':¬4∣r
 ·exact stepTriangle78 u v pad 6 511 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases g'':¬8∣r
 ·exact stepTriangle78 u v pad 3 1023 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 exact stepTriangle78 u v pad 3 2047 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
theorem pr32_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree≤63)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f hd 32 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree≤(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 63 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g':¬4∣r
 ·exact rect72 u v 75 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g'':¬8∣r
 ·exact rect72 u v 75 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 75 3 2047 256 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
theorem pr16_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+16) (cc:p.natDegree≤63)
 (tail:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+8<(p+C a*(Polynomial.X^16*S.e)).natDegree)
 (ne:(p+C a*(Polynomial.X^16*S.e)).natDegree≠S.e.natDegree+12):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f hd 16 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree≤(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 63 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 exact rect72 u v 75 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
def Cases75 (z y m d:ℤ):Prop:=
 y≤5376∨16384≤y∨(y≤9344∧10*m≤4*y+1500)∨(9472≤y∧11*m≤17770+3*y)∨(y=4*z+8192∧4096≤d)∨(y=4*z+4096∧2048≤d)∨(y=4*z+4096∧1024≤d∧4*m≤7600+y)∨(y=4*z+12288∧16*m≤69631+y)∨(y≤6912∧4*z+2048≤y)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem passTri78 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M→m≤(M:ℤ))
 (reb:∀k:ℤ,k=1024∨k=2048∨k=4096→4*z+k≤y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)≤8*z+(y-4*z-k))→k≤d):
 (y≤4*z+8191 ∨ 4*z+8193≤y ∨ 18176≤y ∨ 4096≤d ∨ 256*m≤88*y+2047):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y≤4*z+8191
 ·exact Or.inl small
 right
 by_cases high:4*z+8193≤y
 ·exact Or.inl high
 right
 by_cases big:18176≤y
 ·exact Or.inl big
 right
 have pd:p.natDegree=S.e.natDegree+32:=by omega
 obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
 ·left
  apply reb 4096 (Or.inr (Or.inr rfl)) (by omega)
  intro i
  have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
  omega
 right
 have hh:=bound _ (pr32Tri78 f hd sp ld pd (by omega) tail hi)
 omega
theorem pass75 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M→m≤(M:ℤ))
 (reb:∀k:ℤ,k=1024∨k=2048∨k=4096→4*z+k≤y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)≤8*z+(y-4*z-k))→k≤d):
 Cases75 z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases75
 by_cases yu:y≤5376
 ·left;assumption
 right
 by_cases yl:16384≤y
 ·left;assumption
 right
 have easy (h:Cut S ((37*S.U.natDegree+1000)/100)): (y≤9344∧10*m≤4*y+1500)∨(9472≤y∧11*m≤17770+3*y):=by
  have hh:=bound _ h
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·by_cases hy:y≤9344
  ·obtain ⟨a,b⟩:=f.u4e hd (by decide) 36 (by omega)
   have hn:(linear η high6)≠0:=by intro eq;rw[eq,natDegree_zero] at hd;omega
   have u:Axis S 1 0 36 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨_,hn,hd,b⟩⟩
   have v:Axis S 0 256 0 (256*S.e.natDegree) 128:=(f.axes rfl (c:=72) (by omega) (by omega)).2
   have hh:=bound _ (rect72 u v 9 63 127 181 ((4*S.U.natDegree+1500)/10) 6 1 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  have hh:=bound _ (smallLayer f hd le (rank72 η) 1386 11 (B:=(17770+3*S.U.natDegree)/11) (by omega) (by decide) (by decide) (by omega) (by omega))
  exact .inr (.inl ⟨by omega,by omega⟩)
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 have deg:S.U.natDegree=256*p.natDegree:=by omega
 by_cases ne:¬16∣s
 ·by_cases hy:y≤9344
  ·obtain ⟨u,v⟩:=axes72 f hd s 36 pd (by omega) (by omega)
   by_cases gg0:¬2∣s
   ·have hh:=bound _ (rect72 u v 10 31 255 146 ((4*S.U.natDegree+1500)/10) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg1:¬4∣s
   ·have hh:=bound _ (rect72 u v 10 15 511 103 ((4*S.U.natDegree+1500)/10) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg2:¬8∣s
   ·have hh:=bound _ (rect72 u v 10 7 1023 65 ((4*S.U.natDegree+1500)/10) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases lo:y≤6912
   ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨lo,by omega⟩)))))
   have hh:=bound _ (rect72 u v 11 3 2047 40 ((4*S.U.natDegree+1500)/10) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  obtain ⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
  by_cases gg0:¬2∣s
  ·have hh:=bound _ (rect72 u v 12 31 255 105 ((17770+3*S.U.natDegree)/11) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg1:¬4∣s
  ·have hh:=bound _ (rect72 u v 11 15 511 81 ((17770+3*S.U.natDegree)/11) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg2:¬8∣s
  ·have hh:=bound _ (rect72 u v 11 7 1023 57 ((17770+3*S.U.natDegree)/11) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  have hh:=bound _ (rect72 u v 9 3 2047 31 ((17770+3*S.U.natDegree)/11) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
  exact .inr (.inl ⟨by omega,by omega⟩)
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩))
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact (easy (pr32_75 f hd sp ld pd (by omega) tail hi)).imp_right Or.inl
 by_cases e:s=16
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
  ·refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,reb 2048 (Or.inr (Or.inl rfl)) (by omega) ?_⟩)))
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
  ·have dr:1024≤d:=by
    refine reb 1024 (Or.inl rfl) (by omega) ?_
    intro i
    have hh:=uAqA f sp hz (Or.inl rfl) (by decide) (le_of_eq e12) i
    omega
   refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,dr,?_⟩))))
   by_cases e36:p.natDegree≤36
   ·obtain ⟨u,_⟩:=axes72 f hd 16 36 pd (by decide) (by omega)
    have v:Axis S 1 512 36 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 17 3 2047 53 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   by_cases e46:p.natDegree≤46
   ·obtain ⟨u,_⟩:=axes72 f hd 16 46 pd (by decide) (by omega)
    have v:Axis S 1 512 46 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 21 3 2047 57 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   obtain ⟨u,_⟩:=axes72 f hd 16 63 pd (by decide) (by omega)
   have v:Axis S 1 512 63 (512*S.e.natDegree) (512*12):=
    uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
   have hh:=bound _ (rect72 u v 18 3 2047 46 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   omega
  exact (easy (pr16_75 f hd sp ld pd (by omega) tail hi e12)).imp_right Or.inl
 have he:s=48:=by omega
 obtain ⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
 have hh:=bound _ (rect72 u v 8 1 4095 16 ((69631+S.U.natDegree)/16) 1 3 rfl (by omega) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
end
def Cases (z y m d:ℤ):Prop:=
 ( y≤7000 ∨ 13568≤y ∨ 11*m≤20480+3*y ∨
 (4*z+8192≤y ∧ 4096≤d) ∨ (4*z+4096≤y ∧ y≤8448) ∨
 (4*z+4096≤y ∧ y≤8960 ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9216≤y ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9472≤y ∧ 15*m≤61439+y) ∨
 (4*z+4096≤y ∧ 10240≤y ∧ 13*m≤53247+y)) ∧
 (y≤5376∨16384≤y∨(y≤9344∧10*m≤4*y+1500)∨(9472≤y∧11*m≤17770+3*y)∨(y=4*z+8192∧4096≤d)∨(y=4*z+4096∧2048≤d)∨(y=4*z+4096∧1024≤d∧4*m≤7600+y)∨(y=4*z+12288∧16*m≤69631+y)∨(y≤6912∧4*z+2048≤y)) ∧
 (y≤4*z+8191 ∨ 4*z+8193≤y ∨ 18176≤y ∨ 4096≤d ∨ 256*m≤88*y+2047)
theorem gain72 (f:ℕ→ℤ) (y z:ℤ) (nn:0≤y-4*z)
 (cap:∀i,f i≤8*z+(y-4*z)):
 ∃d:ℤ,0≤d ∧ 0≤y-4*z-d ∧ (∀i,f i≤8*z+(y-4*z-d)) ∧
 (∀k:ℤ,k=1024∨k=2048∨k=4096→4*z+k≤y→(∀i,f i≤8*z+(y-4*z-k))→k≤d):=by
 by_cases a:4*z+4096≤y ∧ ∀i,f i≤8*z+(y-4*z-4096)
 ·exact ⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases c:4*z+2048≤y ∧ ∀i,f i≤8*z+(y-4*z-2048)
 ·refine ⟨2048,by decide,by omega,c.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·decide
  ·exact le_rfl
  ·exact False.elim (a ⟨low,ok⟩)
 by_cases b:4*z+1024≤y ∧ ∀i,f i≤8*z+(y-4*z-1024)
 ·refine ⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·exact le_rfl
  ·exact False.elim (c ⟨low,ok⟩)
  ·exact False.elim (a ⟨low,ok⟩)
 refine ⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl|rfl) low ok
 ·exact False.elim (b ⟨low,ok⟩)
 ·exact False.elim (c ⟨low,ok⟩)
 ·exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem pass72 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M→m≤(M:ℤ))
 (reb:∀k:ℤ,k=1024∨k=2048∨k=4096→4*z+k≤y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)≤8*z+(y-4*z-k))→k≤d):
 Cases z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases
 refine ⟨?_,pass75 η f z y m d ze ye bound reb,passTri78 η f z y m d ze ye bound reb⟩
 by_cases yu:y≤7000
 ·left;assumption
 right
 by_cases yl:13568≤y
 ·left;assumption
 right
 have narrow (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m≤20480+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left
  exact narrow (smallLayer f hd le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (uAi8 f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩)
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (uCR3 f hd sp ld pd (by omega) tail hi))
 have cases: s=16∨s=48:=by omega
 by_cases far:40≤p.natDegree
 ·have hh:=bound _ (base48 f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (base16 f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37≤p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases early:p.natDegree≤33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 ·have drop:1024≤d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|big:=le_or_gt p.natDegree 35
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (uCR2 f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.ucG.umB

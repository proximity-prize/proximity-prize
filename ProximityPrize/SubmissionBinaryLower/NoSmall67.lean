import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
private structure Tri where
 a:BF64
 b:BF64
 c:BF64
 deriving DecidableEq
private structure Row where
 a:BF64
 b:BF64
 c:BF64
 d:BF64
 e:BF64
 f:BF64
 g:BF64
 deriving DecidableEq
private def a9 (q:Tri) (x y:F):F:=η q.a+η q.b*x+η q.c*y
private def a7 (q:Row) (x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem squaring (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>
  rw[BF64.powTwoPow,ih,←_root_.sq,←pow_mul,pow_succ']
private theorem ao (x:BF64):BF64.powTwoPow x 6=x^64:=squaring x 6
private theorem ak (x:BF64):BF64.powTwoPow x 7=x^128:=squaring x 7
private def step (n:BF64) (a b:Tri):Row:=
 ⟨n,BF64.powTwoPow a.a 6,BF64.powTwoPow b.a 7,BF64.powTwoPow a.b 6,BF64.powTwoPow a.c 6,BF64.powTwoPow b.c 7,BF64.powTwoPow b.b 7+BF64.powTwoPow a.c 6⟩
private def a8 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def ab (a:BF64) (q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri) (d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem al (p q:Row) (x y:F):
 a7 η (a8 p q) x y=a7 η p x y+a7 η q x y:=by
 simp only[a7,a8,map_add];ring
private theorem am (a:BF64) (q:Row) (x y:F):
 a7 η (ab a q) x y=η a*a7 η q x y:=by
 simp only[a7,ab,map_mul];ring
private theorem link (n:BF64) (a b:Tri) (x y:F):
 η n+x*(a9 η a x y)^64+y*(a9 η b x y)^128=a7 η (step n a b) x y:=by
 have pow6 (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have pow7 (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[a9,a7,step,ao,ak,pow6,pow7,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first (n a b:BF64) (x y:F):
 η n+x*(η a)^64+y*(η b)^128=a9 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[a9,map_pow];ring
private def nt (j:ℕ):BF64:=YKN YKR j
private def early (j:ℕ):Tri:=
 ⟨nt j,if 6<=j then BF64.powTwoPow (nt (j-6)) 6 else 0,if 7<=j then BF64.powTwoPow (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (early (j-6)) (early (j-7))
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem aK (U:F[X]) (i j:ℕ) (h:j<=i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[←pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def aj (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem ai (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^64+C y*U^128) (j:ℕ):
 aj U j=η (nt j)+x*(if 6<=j then aj U (j-6) else 0)^64+
 y*(if 7<=j then aj U (j-7) else 0)^128:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then aj U (j-i) else 0)^(2^i):=by
  split
  ·exact aK U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold aj nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem aA (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^64+C y*U^128) (j:ℕ) (hj:j<=11):
 aj U j=a9 η (early j) x y:=by
 have base (i:ℕ) (hi:i<6):aj U i=η (nt i):=by
  rw[ai η U x y eq i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[ai η U x y eq j]
 simp only[early,ao,ak]
 by_cases j6:6<=j
 ·rw[ite_eq_left j6,ite_eq_left j6,base _ (by omega)]
  by_cases j7:7<=j
  ·rw[ite_eq_left j7,ite_eq_left j7,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right j7,ite_eq_right j7]
  simp [a9,map_pow,mul_comm]
 rw[ite_eq_right j6,ite_eq_right j6,ite_eq_right (show ¬7<=j by omega),ite_eq_right (show ¬7<=j by omega)]
 simp[a9]
private theorem ap (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^64+C y*U^128) (j:ℕ) (jl:12<=j) (jh:j<=17):
 aj U j=a7 η (part j) x y:=by
 rw[ai η U x y eq j,ite_eq_left (by omega),ite_eq_left (by omega),
  aA η U x y eq _ (by omega),aA η U x y eq _ (by omega),link]
 rfl
private def t0:Tri:=⟨(elt 0x77a3788f548ccee4),(elt 0xa5611996b481e2c0),(elt 0x2d9a888a3ea15440)⟩
private def aB:Row:=basis t0 1 0 0
private theorem aH (x y:F) (rows:∀j:ℕ,15<=j->j<=17->a7 η (part j) x y=0):
 a7 η aB x y=0:=by
 have ident:aB=(a8 (a8 (ab (elt 0x32713b1147853a0e) (part 15)) (ab (elt 0x2ff9d92e7ac81ea9) (part 16))) (ab (elt 0xd833b80ef2434bf6) (part 17))):=by decide +kernel
 rw[ident]
 simp only[al,am,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(elt 0x1bc99fb00dc2ce12),(elt 0x3f6289b5e9ddfbf6),(elt 0xbf0061ccf15a5672)⟩
private def aC:Row:=basis t1 0 1 0
private theorem aI (x y:F) (rows:∀j:ℕ,15<=j->j<=17->a7 η (part j) x y=0):
 a7 η aC x y=0:=by
 have ident:aC=(a8 (a8 (ab (elt 0xccc8f75042749136) (part 15)) (ab (elt 0xc74dc36558e10aa0) (part 16))) (ab (elt 0x62d3ee461247361b) (part 17))):=by decide +kernel
 rw[ident]
 simp only[al,am,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(elt 0x65056ecbe65ddc76),(elt 0x571abcdd5b8e9795),(elt 0x90dc6319cdd5af53)⟩
private def aD:Row:=basis t2 0 0 1
private theorem aJ (x y:F) (rows:∀j:ℕ,15<=j->j<=17->a7 η (part j) x y=0):
 a7 η aD x y=0:=by
 have ident:aD=(a8 (a8 (ab (elt 0xccab8b22584b53d7) (part 15)) (ab (elt 0x7fb1d32dce7dde18) (part 16))) (ab (elt 0x92c2a8d0b3289ee8) (part 17))):=by decide +kernel
 rw[ident]
 simp only[al,am,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def reduce (q:Row):Row:=a8 (a8 (a8 q (ab q.d aB)) (ab q.e aC)) (ab q.f aD)
private theorem reduced (x y:F) (rows:∀j:ℕ,15<=j->j<=17->a7 η (part j) x y=0)
 (q:Row):a7 η (reduce q) x y=a7 η q x y:=by
 simp only[reduce,al,am,aH η x y rows,aI η x y rows,aJ η x y rows,mul_zero,add_zero]
private def aF:Tri:=⟨(elt 92055202510182831),(elt 0x6c99afaa4429a04c),(elt 0x8f588d50acee217)⟩
private def aq:Tri:=⟨(elt 0x7effcd77118fa9d7),(elt 0x1d51008d1cb91a14),(elt 0x4f5ac3874792c5ba)⟩
private def av:Tri:=⟨(elt 0xe764ca882008a7b1),(elt 0xbd135ebae598256b),(elt 0x62cfca9cd5692a95)⟩
private def aw:Tri:=⟨(elt 0x1465f1aaf09b823c),(elt 0xb5efb81d23571057),(elt 0x9c70d052732c82d4)⟩
private def aG:Tri:=⟨0,0,0⟩
theorem KcB (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^64+C y*U^128) (bound:U.natDegree<32768):False:=by
 have high (j:ℕ) (lo:15<=j):aj U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15<=j) (hi:j<=17):a7 η (part j) x y=0:=by
  rw[←ap η U x y eq j (by omega) hi,high j lo]
 have aO:aj U 11=a9 η aF x y:=by
  rw[aA η U x y eq 11 (by decide),show early 11=aF by decide +kernel]
 have aP:aj U 15=a9 η aG x y:=by rw[high _ (by decide)];simp [aG,a9]
 have aL:aj U 12=a9 η aq x y:=by
  rw[ap η U x y eq 12 (by decide) (by decide),←reduced η x y rows,
   show reduce (part 12)=basis aq 0 0 0 by decide +kernel]
  simp [basis,a9,a7]
 have aM:aj U 13=a9 η av x y:=by
  rw[ap η U x y eq 13 (by decide) (by decide),←reduced η x y rows,
   show reduce (part 13)=basis av 0 0 0 by decide +kernel]
  simp [basis,a9,a7]
 have aN:aj U 14=a9 η aw x y:=by
  rw[ap η U x y eq 14 (by decide) (by decide),←reduced η x y rows,
   show reduce (part 14)=basis aw 0 0 0 by decide +kernel]
  simp [basis,a9,a7]
 have r18:a7 η (reduce (step (nt 18) aq aF)) x y=0:=by
  rw[reduced η x y rows,←link,←aL,←aO]
  have e:=ai η U x y eq 18
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have aQ:a7 η (reduce (step (nt 19) av aq)) x y=0:=by
  rw[reduced η x y rows,←link,←aM,←aL]
  have e:=ai η U x y eq 19
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r20:a7 η (reduce (step (nt 20) aw av)) x y=0:=by
  rw[reduced η x y rows,←link,←aN,←aM]
  have e:=ai η U x y eq 20
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r21:a7 η (reduce (step (nt 21) aG aw)) x y=0:=by
  rw[reduced η x y rows,←link,←aP,←aN]
  have e:=ai η U x y eq 21
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have cert:(a8 (a8 (a8 (ab (elt 0x7c768774abca1f2c) (reduce (step (nt 18) aq aF))) (ab (elt 0xaa778cb254975b19) (reduce (step (nt 19) av aq)))) (ab (elt 0x1cc480fafd1c0c6a) (reduce (step (nt 20) aw av)))) (ab (elt 0xc2e53a4776c5655) (reduce (step (nt 21) aG aw))))=⟨1,0,0,0,0,0,0⟩:=by decide +kernel
 have obs:=congrArg (fun r=>a7 η r x y) cert
 simp only[al,am,r18,aQ,r20,r21,mul_zero,add_zero] at obs
 simp [a7] at obs
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67

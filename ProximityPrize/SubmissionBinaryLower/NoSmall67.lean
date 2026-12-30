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
 a : BF64
 b : BF64
 c : BF64
 deriving DecidableEq
private structure Row where
 a : BF64
 b : BF64
 c : BF64
 d : BF64
 e : BF64
 f : BF64
 g : BF64
 deriving DecidableEq
private def val3 (q:Tri)(x y:F):F:=η q.a+η q.b*x+η q.c*y
private def val7 (q:Row)(x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private lemma squaring (x:BF64)(n:ℕ):FastBF64.fastPow2 x n=x^(2^n):=
 FastBF64.fastPow2_eq x n
private lemma powSix (x:BF64):FastBF64.fastPow2 x 6=x^64:=squaring x 6
private lemma powSeven (x:BF64):FastBF64.fastPow2 x 7=x^128:=squaring x 7
private def step (n:BF64)(a b:Tri):Row:=
 ⟨n,FastBF64.fastPow2 a.a 6,FastBF64.fastPow2 b.a 7,FastBF64.fastPow2 a.b 6,FastBF64.fastPow2 a.c 6,FastBF64.fastPow2 b.c 7,FastBF64.fastPow2 b.b 7+FastBF64.fastPow2 a.c 6⟩
private def plus7 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def sc7 (a:BF64)(q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri)(d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private lemma add7 (p q:Row)(x y:F):
 val7 η (plus7 p q) x y=val7 η p x y+val7 η q x y:=by
 simp only[val7,plus7,map_add];ring
private lemma mul7 (a:BF64)(q:Row)(x y:F):
 val7 η (sc7 a q) x y=η a*val7 η q x y:=by
 simp only[val7,sc7,map_mul];ring
private lemma link (n:BF64)(a b:Tri)(x y:F):
 η n+x*(val3 η a x y)^64+y*(val3 η b x y)^128=val7 η (step n a b) x y:=by
 have c (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6;have d (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7;simp only[val3,val7,step,powSix,powSeven,c,d,mul_pow,map_add,map_pow]
 ring_nf
 simp[CharTwo.two_eq_zero]
private lemma first (n a b:BF64)(x y:F):
 η n+x*(η a)^64+y*(η b)^128=val3 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[val3,map_pow];ring
private def nt (j:ℕ):BF64:=atIndex row21 j
private def early (j:ℕ):Tri:=
 ⟨nt j,if 6<=j then FastBF64.fastPow2 (nt (j-6)) 6 else 0,if 7<=j then FastBF64.fastPow2 (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (early (j-6)) (early (j-7))
private lemma low (U:F[X])(i j:ℕ)(h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz;have a:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have b:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr b) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero a)))
private lemma uBd5 (U:F[X])(i j:ℕ)(h:j<= i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have a:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[a,power]
private def atU (U:F[X])(j:ℕ):F:=U.coeff (2^j)
private lemma rec67 (U:F[X])(x y:F)(d:linear η row21=U+C x*U^64+C y*U^128)(j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128:=by
 have c:=congrArg (fun p:F[X]=>p.coeff (2^j)) d
 simp only[coeff_add,coeff_C_mul,uek] at c
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  .exact uBd5 U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6;have b:=sh 7;norm_num only[Nat.reducePow] at a b;rw[a,b] at c;unfold atU nt at *;rw[c]
 ring_nf
 simp[CharTwo.two_eq_zero]
private lemma uAhQ (U:F[X])(x y:F)(c:linear η row21=U+C x*U^64+C y*U^128)(j:ℕ)(d:j<=11):
 atU U j=val3 η (early j) x y:=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[rec67 η U x y c i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[rec67 η U x y c j];simp only[early,powSix,powSeven]
 by_cases a:6<=j
 .rw[ite_eq_left a,ite_eq_left a,base _ (by omega)]
  by_cases b:7<=j
  .rw[ite_eq_left b,ite_eq_left b,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right b,ite_eq_right b];simp[val3,map_pow,mul_comm]
 rw[ite_eq_right a,ite_eq_right a,ite_eq_right (show ¬7<=j by omega),ite_eq_right (show ¬7<=j by omega)]
 simp[val3]
private lemma uAVU (U:F[X])(x y:F)(a:linear η row21=U+C x*U^64+C y*U^128)(j:ℕ)(c:12<=j)(b:j<=17):
 atU U j=val7 η (part j) x y:=by
 rw[rec67 η U x y a j,ite_eq_left (by omega),ite_eq_left (by omega),
    uAhQ η U x y a _ (by omega),uAhQ η U x y a _ (by omega),link]
 rfl
private def t0:Tri:=⟨(elt 0x77a3788f548ccee4),(elt 0xa5611996b481e2c0),(elt 0x2d9a888a3ea15440)⟩
private def rel0:Row:=basis t0 1 0 0
private lemma init0 (x y:F)(rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel0 x y=0:=by
 have a:rel0=(plus7 (plus7 (sc7 (elt 0x32713b1147853a0e) (part 15)) (sc7 (elt 0x2ff9d92e7ac81ea9) (part 16))) (sc7 (elt 0xd833b80ef2434bf6) (part 17))):=by decide +kernel
 rw[a]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(elt 0x1bc99fb00dc2ce12),(elt 0x3f6289b5e9ddfbf6),(elt 0xbf0061ccf15a5672)⟩
private def rel1:Row:=basis t1 0 1 0
private lemma init1 (x y:F)(rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel1 x y=0:=by
 have a:rel1=(plus7 (plus7 (sc7 (elt 0xccc8f75042749136) (part 15)) (sc7 (elt 0xc74dc36558e10aa0) (part 16))) (sc7 (elt 0x62d3ee461247361b) (part 17))):=by decide +kernel
 rw[a]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(elt 0x65056ecbe65ddc76),(elt 0x571abcdd5b8e9795),(elt 0x90dc6319cdd5af53)⟩
private def rel2:Row:=basis t2 0 0 1
private lemma init2 (x y:F)(rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel2 x y=0:=by
 have a:rel2=(plus7 (plus7 (sc7 (elt 0xccab8b22584b53d7) (part 15)) (sc7 (elt 0x7fb1d32dce7dde18) (part 16))) (sc7 (elt 0x92c2a8d0b3289ee8) (part 17))):=by decide +kernel
 rw[a]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def reduce (q:Row):Row:=plus7 (plus7 (plus7 q (sc7 q.d rel0)) (sc7 q.e rel1)) (sc7 q.f rel2)
private lemma reduced (x y:F)(rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0)(q:Row):val7 η (reduce q) x y=val7 η q x y:=by simp only[reduce,add7,mul7,init0 η x y rows,init1 η x y rows,init2 η x y rows,mul_zero,add_zero]
private def t11:Tri:=⟨(elt 92055202510182831),(elt 0x6c99afaa4429a04c),(elt 0x8f588d50acee217)⟩
private def t12:Tri:=⟨(elt 0x7effcd77118fa9d7),(elt 0x1d51008d1cb91a14),(elt 0x4f5ac3874792c5ba)⟩
private def t13:Tri:=⟨(elt 0xe764ca882008a7b1),(elt 0xbd135ebae598256b),(elt 0x62cfca9cd5692a95)⟩
private def t14:Tri:=⟨(elt 0x1465f1aaf09b823c),(elt 0xb5efb81d23571057),(elt 0x9c70d052732c82d4)⟩
private def t15:Tri:=⟨0,0,0⟩
lemma uA91 (U:F[X])(x y:F)(a:linear η row21=U+C x*U^64+C y*U^128)(bound:U.natDegree<32768):False:=by
 have b (j:ℕ) (lo:15<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15<=j) (hi:j<=17):val7 η (part j) x y=0:=by
  rw[<-uAVU η U x y a j (by omega) hi,b j lo]
 have i:atU U 11=val3 η t11 x y:=by
  rw[uAhQ η U x y a 11 (by decide),show early 11=t11 by decide +kernel]
 have k:atU U 15=val3 η t15 x y:=by rw[b _ (by decide)];simp[t15,val3]
 have c:atU U 12=val3 η t12 x y:=by
  rw[uAVU η U x y a 12 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 12)=basis t12 0 0 0 by decide +kernel]
  simp[basis,val3,val7]
 have d:atU U 13=val3 η t13 x y:=by
  rw[uAVU η U x y a 13 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 13)=basis t13 0 0 0 by decide +kernel]
  simp[basis,val3,val7]
 have f:atU U 14=val3 η t14 x y:=by
  rw[uAVU η U x y a 14 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 14)=basis t14 0 0 0 by decide +kernel]
  simp[basis,val3,val7]
 have l:val7 η (reduce (step (nt 18) t12 t11)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c,<-i];have e:=rec67 η U x y a 18;rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have m:val7 η (reduce (step (nt 19) t13 t12)) x y=0:=by
  rw[reduced η x y rows,<-link,<-d,<-c];have e:=rec67 η U x y a 19;rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have n:val7 η (reduce (step (nt 20) t14 t13)) x y=0:=by
  rw[reduced η x y rows,<-link,<-f,<-d];have e:=rec67 η U x y a 20;rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have o:val7 η (reduce (step (nt 21) t15 t14)) x y=0:=by
  rw[reduced η x y rows,<-link,<-k,<-f];have e:=rec67 η U x y a 21;rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have h:(plus7 (plus7 (plus7 (sc7 (elt 0x7c768774abca1f2c) (reduce (step (nt 18) t12 t11))) (sc7 (elt 0xaa778cb254975b19) (reduce (step (nt 19) t13 t12)))) (sc7 (elt 0x1cc480fafd1c0c6a) (reduce (step (nt 20) t14 t13)))) (sc7 (elt 0xc2e53a4776c5655) (reduce (step (nt 21) t15 t14))))=⟨1,0,0,0,0,0,0⟩:=by decide +kernel
 have g:=congrArg (fun r=>val7 η r x y) h
 simp only[add7,mul7,l,m,n,o,mul_zero,add_zero] at g;simp[val7] at g
end

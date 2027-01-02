import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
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
private def a8d(q:Tri)(x y:F):F:=η q.a+η q.b*x+η q.c*y
private def aIm(q:Row)(x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem fT5(x:BF64)(n:ℕ):Ts.a2i x n=x^(2^n):=
 Ts.ctf x n
private theorem gaP(x:BF64):Ts.a2i x 6=x^64:=fT5 x 6
private theorem fTF(x:BF64):Ts.a2i x 7=x^128:=fT5 x 7
private def step(n:BF64)(a b:Tri):Row:=
 ⟨n,Ts.a2i a.a 6,Ts.a2i b.a 7,Ts.a2i a.b 6,Ts.a2i a.c 6,Ts.a2i b.c 7,Ts.a2i b.b 7+Ts.a2i a.c 6⟩
private def bi4(p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def sc7(a:BF64)(q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis(q:Tri)(d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem c4W(p q:Row)(x y:F):
 aIm η (bi4 p q) x y=aIm η p x y+aIm η q x y:=by
 simp only[aIm,bi4,map_add];ring
private theorem dgi(a:BF64)(q:Row)(x y:F):
 aIm η (sc7 a q) x y=η a*aIm η q x y:=by
 simp only[aIm,sc7,map_mul];ring
private theorem link(n:BF64)(a b:Tri)(x y:F):
 η n+x*(a8d η a x y)^64+y*(a8d η b x y)^128=aIm η (step n a b) x y:=by
 have c (a:F)(b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have d (a:F)(b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[a8d,aIm,step,gaP,fTF,c,d,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first(n a b:BF64)(x y:F):
 η n+x*(η a)^64+y*(η b)^128=a8d η ⟨n,a^64,b^128⟩ x y:=by
 simp only[a8d,map_pow];ring
private def nt(j:ℕ):BF64:=Gg aou j
private def aot(j:ℕ):Tri:=
 ⟨nt j,if 6<=j then Ts.a2i (nt (j-6)) 6 else 0,if 7<=j then Ts.a2i (nt (j-7)) 7 else 0⟩
private def part(j:ℕ):Row:=step (nt j) (aot (j-6)) (aot (j-7))
private theorem low(U:F[X])(i j:ℕ)(h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra c
 obtain⟨k,e,_⟩:=uiL U j _ c
 have a:k≠0:=by intro z;rw[z,zero_mul] at e;exact(pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have b:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact(not_le.mpr b) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero a)))
private theorem lpd(U:F[X])(i j:ℕ)(h:j<=i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have a:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[a,QB]
private def atU(U:F[X])(j:ℕ):F:=U.coeff (2^j)
private theorem ch0(U:F[X])(x y:F)
 (e:linear η aou=U+C x*U^64+C y*U^128)(j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128:=by
 have c:=congrArg (fun p:F[X]=>p.coeff (2^j)) e
 simp only[coeff_add,coeff_C_mul,uek] at c
 have d (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  ·exact lpd U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=d 6
 have b:=d 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at c
 unfold atU nt at *
 rw[c]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem ftk(U:F[X])(x y:F)
 (d:linear η aou=U+C x*U^64+C y*U^128)(j:ℕ)(e:j<=11):
 atU U j=a8d η (aot j) x y:=by
 have a (i:ℕ)(hi:i<6):atU U i=η (nt i):=by
  rw[ch0 η U x y d i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[ch0 η U x y d j]
 simp only[aot,gaP,fTF]
 by_cases b:6<=j
 ·rw[ite_eq_left b,ite_eq_left b,a _ (by omega)]
  by_cases c:7<=j
  ·rw[ite_eq_left c,ite_eq_left c,a _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right c,ite_eq_right c]
  simp [a8d,map_pow,mul_comm]
 rw[ite_eq_right b,ite_eq_right b,ite_eq_right (show ¬7<=j by omega),ite_eq_right (show ¬7<=j by omega)]
 simp[a8d]
private theorem egR(U:F[X])(x y:F)
 (a:linear η aou=U+C x*U^64+C y*U^128)(j:ℕ)(c:12<=j)(b:j<=17):
 atU U j=aIm η (part j) x y:=by
 rw[ch0 η U x y a j,ite_eq_left (by omega),ite_eq_left (by omega),
    ftk η U x y a _ (by omega),ftk η U x y a _ (by omega),link]
 rfl
private def t0:Tri:=⟨(iU 8620866668711431908),(iU 11916834224063242944),(iU 3286089005457822784)⟩
private def fkW:Row:=basis t0 1 0 0
private theorem jmV(x y:F)(rows:∀j:ℕ,15<=j->j<=17->aIm η (part j) x y=0):
 aIm η fkW x y=0:=by
 have a:fkW=(bi4 (bi4 (sc7 (iU 3634751319665097230) (part 15)) (sc7 (iU 3457032982635224745) (part 16))) (sc7 (iU 15578997910338227190) (part 17))):=by decide+kernel
 rw[a]
 simp only[c4W,dgi,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(iU 2002307087836827154),(iU 4567364386512829430),(iU 13763107994094687858)⟩
private def fkX:Row:=basis t1 0 1 0
private theorem jmW(x y:F)(rows:∀j:ℕ,15<=j->j<=17->aIm η (part j) x y=0):
 aIm η fkX x y=0:=by
 have a:fkX=(bi4 (bi4 (sc7 (iU 14756316103163810102) (part 15)) (sc7 (iU 14361349626804636320) (part 16))) (sc7 (iU 7121297420524664347) (part 17))):=by decide+kernel
 rw[a]
 simp only[c4W,dgi,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(iU 7279346194736602230),(iU 6276536689604073365),(iU 10438326998816632659)⟩
private def fkY:Row:=basis t2 0 0 1
private theorem jmX(x y:F)(rows:∀j:ℕ,15<=j->j<=17->aIm η (part j) x y=0):
 aIm η fkY x y=0:=by
 have a:fkY=(bi4 (bi4 (sc7 (iU 14748034384381301719) (part 15)) (sc7 (iU 9201367707385978392) (part 16))) (sc7 (iU 10575200489331793640) (part 17))):=by decide+kernel
 rw[a]
 simp only[c4W,dgi,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def reduce(q:Row):Row:=bi4 (bi4 (bi4 q (sc7 q.d fkW)) (sc7 q.e fkX)) (sc7 q.f fkY)
private theorem reduced(x y:F)(rows:∀j:ℕ,15<=j->j<=17->aIm η (part j) x y=0)
 (q:Row):aIm η (reduce q) x y=aIm η q x y:=by
 simp only[reduce,c4W,dgi,jmV η x y rows,jmW η x y rows,jmX η x y rows,mul_zero,add_zero]
private def Kz:Tri:=⟨(iU 92055202510182831),(iU 7825478973355827276),(iU 645572570188276247)⟩
private def Ma:Tri:=⟨(iU 9151258879119567319),(iU 2112470306285754900),(iU 5718097662689068474)⟩
private def sM:Tri:=⟨(iU 16673674406434219953),(iU 13624337454534763883),(iU 7120132310840191637)⟩
private def MW:Tri:=⟨(iU 1469846569889792572),(iU 13109899475585273943),(iU 11272738919846544084)⟩
private def t15:Tri:=⟨0,0,0⟩
theorem hBo(U:F[X])(x y:F)
 (c:linear η aou=U+C x*U^64+C y*U^128)(bound:U.natDegree<32768):False:=by
 have b (j:ℕ)(lo:15<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have a (j:ℕ)(lo:15<=j)(hi:j<=17):aIm η (part j) x y=0:=by
  rw[<-egR η U x y c j (by omega) hi,b j lo]
 have l:atU U 11=a8d η Kz x y:=by
  rw[ftk η U x y c 11 (by decide),show aot 11=Kz by decide+kernel]
 have m:atU U 15=a8d η t15 x y:=by rw[b _ (by decide)];simp [t15,a8d]
 have d:atU U 12=a8d η Ma x y:=by
  rw[egR η U x y c 12 (by decide) (by decide),<-reduced η x y a,
    show reduce (part 12)=basis Ma 0 0 0 by decide+kernel]
  simp [basis,a8d,aIm]
 have f:atU U 13=a8d η sM x y:=by
  rw[egR η U x y c 13 (by decide) (by decide),<-reduced η x y a,
    show reduce (part 13)=basis sM 0 0 0 by decide+kernel]
  simp [basis,a8d,aIm]
 have g:atU U 14=a8d η MW x y:=by
  rw[egR η U x y c 14 (by decide) (by decide),<-reduced η x y a,
    show reduce (part 14)=basis MW 0 0 0 by decide+kernel]
  simp [basis,a8d,aIm]
 have n:aIm η (reduce (step (nt 18) Ma Kz)) x y=0:=by
  rw[reduced η x y a,<-link,<-d,<-l]
  have e:=ch0 η U x y c 18
  rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have o:aIm η (reduce (step (nt 19) sM Ma)) x y=0:=by
  rw[reduced η x y a,<-link,<-f,<-d]
  have e:=ch0 η U x y c 19
  rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have p:aIm η (reduce (step (nt 20) MW sM)) x y=0:=by
  rw[reduced η x y a,<-link,<-g,<-f]
  have e:=ch0 η U x y c 20
  rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have q:aIm η (reduce (step (nt 21) t15 MW)) x y=0:=by
  rw[reduced η x y a,<-link,<-m,<-g]
  have e:=ch0 η U x y c 21
  rw[b _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have h:(bi4 (bi4 (bi4 (sc7 (iU 8968504643123027756) (reduce (step (nt 18) Ma Kz))) (sc7 (iU 12283441206227589913) (reduce (step (nt 19) sM Ma)))) (sc7 (iU 2072923543973923946) (reduce (step (nt 20) MW sM)))) (sc7 (iU 877730943227156053) (reduce (step (nt 21) t15 MW))))=⟨1,0,0,0,0,0,0⟩:=by decide+kernel
 have k:=congrArg (fun r=>aIm η r x y) h
 simp only[c4W,dgi,n,o,p,q,mul_zero,add_zero] at k
 simp [aIm] at k

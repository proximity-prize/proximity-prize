import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F)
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
private def K4 (q:Tri) (x y:F):F:=η q.a+η q.b*x+η q.c*y
private def K2 (q:Row) (x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem L8 (x:BF64) (n:ℕ):FastBF64.C6I x n=x^(2^n):=
 FastBF64.HSY x n
private theorem L9 (x:BF64):FastBF64.C6I x 6=x^64:=L8 x 6
private theorem L7 (x:BF64):FastBF64.C6I x 7=x^128:=L8 x 7
private def step (n:BF64) (a b:Tri):Row:=
 ⟨n,FastBF64.C6I a.a 6,FastBF64.C6I b.a 7,FastBF64.C6I a.b 6,FastBF64.C6I a.c 6,FastBF64.C6I b.c 7,FastBF64.C6I b.b 7+FastBF64.C6I a.c 6⟩
private def K5 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def K3 (a:BF64) (q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri) (d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem K7 (p q:Row) (x y:F):
 K2 η (K5 p q) x y=K2 η p x y+K2 η q x y:=by
 simp only[K2,K5,map_add];ring
private theorem K8 (a:BF64) (q:Row) (x y:F):
 K2 η (K3 a q) x y=η a*K2 η q x y:=by
 simp only[K2,K3,map_mul];ring
private theorem link (n:BF64) (a b:Tri) (x y:F):
 η n+x*(K4 η a x y)^64+y*(K4 η b x y)^128=K2 η (step n a b) x y:=by
 have pow6 (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have pow7 (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[K4,K2,step,L9,L7,pow6,pow7,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first (n a b:BF64) (x y:F):
 η n+x*(η a)^64+y*(η b)^128=K4 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[K4,map_pow];ring
private def nt (j:ℕ):BF64:=pI Ai1 j
private def AWy (j:ℕ):Tri:=
 ⟨nt j,if 6<=j then FastBF64.C6I (nt (j-6)) 6 else 0,if 7<=j then FastBF64.C6I (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (AWy (j-6)) (AWy (j-7))
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem Lg (U:F[X]) (i j:ℕ) (h:j<=i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[eq,AEK]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem K6 (U:F[X]) (x y:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128) (j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  .exact Lg U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold atU nt at*
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem L6 (U:F[X]) (x y:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128) (j:ℕ) (hj:j<=11):
 atU U j=K4 η (AWy j) x y:=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[K6 η U x y eq i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[K6 η U x y eq j]
 simp only[AWy,L9,L7]
 by_cases j6:6<=j
 .rw[ite_eq_left j6,ite_eq_left j6,base _ (by omega)]
  by_cases j7:7<=j
  .rw[ite_eq_left j7,ite_eq_left j7,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right j7,ite_eq_right j7]
  simp [K4,map_pow,mul_comm]
 rw[ite_eq_right j6,ite_eq_right j6,ite_eq_right (show ¬7<=j by omega),ite_eq_right (show ¬7<=j by omega)]
 simp[K4]
private theorem K9 (U:F[X]) (x y:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128) (j:ℕ) (jl:12<=j) (jh:j<=17):
 atU U j=K2 η (part j) x y:=by
 rw[K6 η U x y eq j,ite_eq_left (by omega),ite_eq_left (by omega),
    L6 η U x y eq _ (by omega),L6 η U x y eq _ (by omega),link]
 rfl
private def t0:Tri:=⟨(HE 8620866668711431908),(HE 11916834224063242944),(HE 3286089005457822784)⟩
private def G0Y:Row:=basis t0 1 0 0
private theorem LL (x y:F) (rows:∀j:ℕ,15<=j->j<=17->K2 η (part j) x y=0):
 K2 η G0Y x y=0:=by
 have ident:G0Y=(K5 (K5 (K3 (HE 3634751319665097230) (part 15)) (K3 (HE 3457032982635224745) (part 16))) (K3 (HE 15578997910338227190) (part 17))):=by decide+kernel
 rw[ident]
 simp only[K7,K8,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(HE 2002307087836827154),(HE 4567364386512829430),(HE 13763107994094687858)⟩
private def Kj:Row:=basis t1 0 1 0
private theorem LP (x y:F) (rows:∀j:ℕ,15<=j->j<=17->K2 η (part j) x y=0):
 K2 η Kj x y=0:=by
 have ident:Kj=(K5 (K5 (K3 (HE 14756316103163810102) (part 15)) (K3 (HE 14361349626804636320) (part 16))) (K3 (HE 7121297420524664347) (part 17))):=by decide+kernel
 rw[ident]
 simp only[K7,K8,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(HE 7279346194736602230),(HE 6276536689604073365),(HE 10438326998816632659)⟩
private def L5:Row:=basis t2 0 0 1
private theorem LR (x y:F) (rows:∀j:ℕ,15<=j->j<=17->K2 η (part j) x y=0):
 K2 η L5 x y=0:=by
 have ident:L5=(K5 (K5 (K3 (HE 14748034384381301719) (part 15)) (K3 (HE 9201367707385978392) (part 16))) (K3 (HE 10575200489331793640) (part 17))):=by decide+kernel
 rw[ident]
 simp only[K7,K8,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def reduce (q:Row):Row:=K5 (K5 (K5 q (K3 q.d G0Y)) (K3 q.e Kj)) (K3 q.f L5)
private theorem reduced (x y:F) (rows:∀j:ℕ,15<=j->j<=17->K2 η (part j) x y=0)
 (q:Row):K2 η (reduce q) x y=K2 η q x y:=by
 simp only[reduce,K7,K8,LL η x y rows,LP η x y rows,LR η x y rows,mul_zero,add_zero]
private def Yk:Tri:=⟨(HE 92055202510182831),(HE 7825478973355827276),(HE 645572570188276247)⟩
private def VG:Tri:=⟨(HE 9151258879119567319),(HE 2112470306285754900),(HE 5718097662689068474)⟩
private def Ry:Tri:=⟨(HE 16673674406434219953),(HE 13624337454534763883),(HE 7120132310840191637)⟩
private def oT:Tri:=⟨(HE 1469846569889792572),(HE 13109899475585273943),(HE 11272738919846544084)⟩
private def XH:Tri:=⟨0,0,0⟩
theorem Mrf (U:F[X]) (x y:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128) (bound:U.natDegree<32768):False:=by
 have high (j:ℕ) (lo:15<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15<=j) (hi:j<=17):K2 η (part j) x y=0:=by
  rw[<-K9 η U x y eq j (by omega) hi,high j lo]
 have c11:atU U 11=K4 η Yk x y:=by
  rw[L6 η U x y eq 11 (by decide),show AWy 11=Yk by decide+kernel]
 have c15:atU U 15=K4 η XH x y:=by rw[high _ (by decide)];simp [XH,K4]
 have LC:atU U 12=K4 η VG x y:=by
  rw[K9 η U x y eq 12 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 12)=basis VG 0 0 0 by decide+kernel]
  simp [basis,K4,K2]
 have c13:atU U 13=K4 η Ry x y:=by
  rw[K9 η U x y eq 13 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 13)=basis Ry 0 0 0 by decide+kernel]
  simp [basis,K4,K2]
 have LI:atU U 14=K4 η oT x y:=by
  rw[K9 η U x y eq 14 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 14)=basis oT 0 0 0 by decide+kernel]
  simp [basis,K4,K2]
 have LQ:K2 η (reduce (step (nt 18) VG Yk)) x y=0:=by
  rw[reduced η x y rows,<-link,<-LC,<-c11]
  have e:=K6 η U x y eq 18
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have Oc:K2 η (reduce (step (nt 19) Ry VG)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c13,<-LC]
  have e:=K6 η U x y eq 19
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have Ot:K2 η (reduce (step (nt 20) oT Ry)) x y=0:=by
  rw[reduced η x y rows,<-link,<-LI,<-c13]
  have e:=K6 η U x y eq 20
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have O6:K2 η (reduce (step (nt 21) XH oT)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c15,<-LI]
  have e:=K6 η U x y eq 21
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have cert:(K5 (K5 (K5 (K3 (HE 8968504643123027756) (reduce (step (nt 18) VG Yk))) (K3 (HE 12283441206227589913) (reduce (step (nt 19) Ry VG)))) (K3 (HE 2072923543973923946) (reduce (step (nt 20) oT Ry)))) (K3 (HE 877730943227156053) (reduce (step (nt 21) XH oT))))=⟨1,0,0,0,0,0,0⟩:=by decide+kernel
 have obs:=congrArg (fun r=>K2 η r x y) cert
 simp only[K7,K8,LQ,Oc,Ot,O6,mul_zero,add_zero] at obs
 simp [K2] at obs
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67

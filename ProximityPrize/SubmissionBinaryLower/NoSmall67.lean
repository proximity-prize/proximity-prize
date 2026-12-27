import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false

set_option linter.all false

set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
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
private def val3 (q:Tri) (x y:F):F:=η q.a+η q.b*x+η q.c*y
private def val7 (q:Row) (x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem squaring (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>
  rw[BF64.powTwoPow,ih,←_root_.sq,←pow_mul,pow_succ']
private theorem powSix (x:BF64):BF64.powTwoPow x 6=x^64:=squaring x 6
private theorem powSeven (x:BF64):BF64.powTwoPow x 7=x^128:=squaring x 7
private def step (n:BF64) (a b:Tri):Row:=
 ⟨n,BF64.powTwoPow a.a 6,BF64.powTwoPow b.a 7,BF64.powTwoPow a.b 6,BF64.powTwoPow a.c 6,BF64.powTwoPow b.c 7,BF64.powTwoPow b.b 7+BF64.powTwoPow a.c 6⟩
private def plus7 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def sc7 (a:BF64) (q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri) (d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem add7 (p q:Row) (x y:F):
 val7 η (plus7 p q) x y=val7 η p x y+val7 η q x y:=by
 simp only[val7,plus7,map_add];ring
private theorem mul7 (a:BF64) (q:Row) (x y:F):
 val7 η (sc7 a q) x y=η a*val7 η q x y:=by
 simp only[val7,sc7,map_mul];ring
private theorem link (n:BF64) (a b:Tri) (x y:F):
 η n+x*(val3 η a x y)^64+y*(val3 η b x y)^128=val7 η (step n a b) x y:=by
 have pow6 (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have pow7 (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[val3,val7,step,powSix,powSeven,pow6,pow7,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first (n a b:BF64) (x y:F):
 η n+x*(η a)^64+y*(η b)^128=val3 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[val3,map_pow];ring
private def nt (j:ℕ):BF64:=atIndex row21 j
private def early (j:ℕ):Tri:=
 ⟨nt j,if 6≤j then BF64.powTwoPow (nt (j-6)) 6 else 0,if 7≤j then BF64.powTwoPow (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (early (j-6)) (early (j-7))

private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=support_pow U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem coeffShift67 (U:F[X]) (i j:ℕ) (h:j≤ i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[←pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem rec67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ):
 atU U j=η (nt j)+x*(if 6≤j then atU U (j-6) else 0)^64+
 y*(if 7≤j then atU U (j-7) else 0)^128:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,coeff_linear] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i≤j then atU U (j-i) else 0)^(2^i):=by
  split
  ·exact coeffShift67 U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold atU nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem initial67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (hj:j≤11):
 atU U j=val3 η (early j) x y:=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[rec67 η U x y eq i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[rec67 η U x y eq j]
 simp only[early,powSix,powSeven]
 by_cases j6:6≤j
 ·rw[ite_eq_left j6,ite_eq_left j6,base _ (by omega)]
  by_cases j7:7≤j
  ·rw[ite_eq_left j7,ite_eq_left j7,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right j7,ite_eq_right j7]
  simp [val3,map_pow,mul_comm]
 rw[ite_eq_right j6,ite_eq_right j6,ite_eq_right (show ¬7≤j by omega),ite_eq_right (show ¬7≤j by omega)]
 simp[val3]
private theorem middle67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (jl:12≤j) (jh:j≤17):
 atU U j=val7 η (part j) x y:=by
 rw[rec67 η U x y eq j,ite_eq_left (by omega),ite_eq_left (by omega),
    initial67 η U x y eq _ (by omega),initial67 η U x y eq _ (by omega),link]
 rfl
private def t0:Tri:=⟨(elt 8620866668711431908),(elt 11916834224063242944),(elt 3286089005457822784)⟩
private def rel0:Row:=basis t0 1 0 0
private theorem init0 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel0 x y=0:=by
 have ident:rel0=(plus7 (plus7 (sc7 (elt 3634751319665097230) (part 15)) (sc7 (elt 3457032982635224745) (part 16))) (sc7 (elt 15578997910338227190) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(elt 2002307087836827154),(elt 4567364386512829430),(elt 13763107994094687858)⟩
private def rel1:Row:=basis t1 0 1 0
private theorem init1 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel1 x y=0:=by
 have ident:rel1=(plus7 (plus7 (sc7 (elt 14756316103163810102) (part 15)) (sc7 (elt 14361349626804636320) (part 16))) (sc7 (elt 7121297420524664347) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(elt 7279346194736602230),(elt 6276536689604073365),(elt 10438326998816632659)⟩
private def rel2:Row:=basis t2 0 0 1
private theorem init2 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel2 x y=0:=by
 have ident:rel2=(plus7 (plus7 (sc7 (elt 14748034384381301719) (part 15)) (sc7 (elt 9201367707385978392) (part 16))) (sc7 (elt 10575200489331793640) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]

private def reduce (q:Row):Row:=plus7 (plus7 (plus7 q (sc7 q.d rel0)) (sc7 q.e rel1)) (sc7 q.f rel2)
private theorem reduced (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0)
 (q:Row):val7 η (reduce q) x y=val7 η q x y:=by
 simp only[reduce,add7,mul7,init0 η x y rows,init1 η x y rows,init2 η x y rows,mul_zero,add_zero]
private def t11:Tri:=⟨(elt 92055202510182831),(elt 7825478973355827276),(elt 645572570188276247)⟩
private def t12:Tri:=⟨(elt 9151258879119567319),(elt 2112470306285754900),(elt 5718097662689068474)⟩
private def t13:Tri:=⟨(elt 16673674406434219953),(elt 13624337454534763883),(elt 7120132310840191637)⟩
private def t14:Tri:=⟨(elt 1469846569889792572),(elt 13109899475585273943),(elt 11272738919846544084)⟩
private def t15:Tri:=⟨0,0,0⟩

/-- The coefficients at indices 15 through 21 exclude an additive
composition with a right factor of degree below 32768. -/
theorem noSmall67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (bound:U.natDegree<32768):False:=by
 have high (j:ℕ) (lo:15≤j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15≤j) (hi:j≤17):val7 η (part j) x y=0:=by
  rw[←middle67 η U x y eq j (by omega) hi,high j lo]
 have c11:atU U 11=val3 η t11 x y:=by
  rw[initial67 η U x y eq 11 (by decide),show early 11=t11 by decide +kernel]
 have c15:atU U 15=val3 η t15 x y:=by rw[high _ (by decide)];simp [t15,val3]
 have c12:atU U 12=val3 η t12 x y:=by
  rw[middle67 η U x y eq 12 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 12)=basis t12 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c13:atU U 13=val3 η t13 x y:=by
  rw[middle67 η U x y eq 13 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 13)=basis t13 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c14:atU U 14=val3 η t14 x y:=by
  rw[middle67 η U x y eq 14 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 14)=basis t14 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have r18:val7 η (reduce (step (nt 18) t12 t11)) x y=0:=by
  rw[reduced η x y rows,←link,←c12,←c11]
  have e:=rec67 η U x y eq 18
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r19:val7 η (reduce (step (nt 19) t13 t12)) x y=0:=by
  rw[reduced η x y rows,←link,←c13,←c12]
  have e:=rec67 η U x y eq 19
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r20:val7 η (reduce (step (nt 20) t14 t13)) x y=0:=by
  rw[reduced η x y rows,←link,←c14,←c13]
  have e:=rec67 η U x y eq 20
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r21:val7 η (reduce (step (nt 21) t15 t14)) x y=0:=by
  rw[reduced η x y rows,←link,←c15,←c14]
  have e:=rec67 η U x y eq 21
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have cert:(plus7 (plus7 (plus7 (sc7 (elt 8968504643123027756) (reduce (step (nt 18) t12 t11))) (sc7 (elt 12283441206227589913) (reduce (step (nt 19) t13 t12)))) (sc7 (elt 2072923543973923946) (reduce (step (nt 20) t14 t13)))) (sc7 (elt 877730943227156053) (reduce (step (nt 21) t15 t14))))=⟨1,0,0,0,0,0,0⟩:=by decide +kernel
 have obs:=congrArg (fun r=>val7 η r x y) cert
 simp only[add7,mul7,r18,r19,r20,r21,mul_zero,add_zero] at obs
 simp [val7] at obs
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67

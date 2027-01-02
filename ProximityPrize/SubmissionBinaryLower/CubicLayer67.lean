import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section UnitSplitCubic67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Fq Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma single{x y a r:F[X]}(b:IsCoprime y x)
 (dy:1600<y.natDegree)(c:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma bzp{a b c d f g h x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)
 (j:a.natDegree<=1600)
 (db:b.natDegree<=1600)
 (k:c.natDegree<=1600)
 (l:d.natDegree<=1600)
 (m:f.natDegree<=1600)
 (dg:g.natDegree<=1600)
 (o:h.natDegree<=1600)
 (n:a*x^6+b*x^5*y+c*x^4*y^2+d*x^3*y^3+f*x^2*y^4+g*x*y^5+h*y^6=0):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0:=by
 obtain⟨za,z⟩:=single (r:=b*x^5+c*x^4*y+d*x^3*y^2+f*x^2*y^3+g*x*y^4+h*y^5) e dy j 6 (by linear_combination n)
 obtain⟨zb,z⟩:=single (r:=c*x^4+d*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4) e dy db 5 (by linear_combination z)
 obtain⟨zc,z⟩:=single (r:=d*x^3+f*x^2*y+g*x*y^2+h*y^3) e dy k 4 (by linear_combination z)
 obtain⟨zd,z⟩:=single (r:=f*x^2+g*x*y+h*y^2) e dy l 3 (by linear_combination z)
 obtain⟨zf,z⟩:=single (r:=g*x+h*y) e dy m 2 (by linear_combination z)
 obtain⟨zg,z⟩:=single (r:=h) e dy dg 1 (by linear_combination z)
 exact⟨za,zb,zc,zd,zf,zg,z⟩
lemma specialize{A B C₀ D E G H J a b c d e f g h x y:F[X]}(U:IsCoprime y x)(s:1600<max x.natDegree y.natDegree)
 (t:A.natDegree<=800)
 (v:B.natDegree<=800)
 (j:C₀.natDegree<=800)
 (w:D.natDegree<=800)
 (C:E.natDegree<=800)
 (I:G.natDegree<=800)
 (M:H.natDegree<=800)
 (N:J.natDegree<=800)
 (O:a.natDegree<=800)
 (db:b.natDegree<=800)
 (P:c.natDegree<=800)
 (Q:d.natDegree<=800)
 (R:e.natDegree<=800)
 (S:f.natDegree<=800)
 (dg:g.natDegree<=800)
 (T:h.natDegree<=800)
 (V:XL A B C₀ D x y*XL e f g h x y=XL E G H J x y*XL a b c d x y)(l:F[X]):
 XL A B C₀ D l 1*XL e f g h l 1=XL E G H J l 1*XL a b c d l 1:=by
 unfold XL at *
 let k:=(A*e)-(E*a)
 have W:k.natDegree<=1600:=by
  unfold k
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t R)) (natDegree_mul_le.trans (Nat.add_le_add C O)))
 let m:=(A*f+B*e)-(E*b+G*a)
 have i:m.natDegree<=1600:=by
  unfold m
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t S)) (natDegree_mul_le.trans (Nat.add_le_add v R)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C db)) (natDegree_mul_le.trans (Nat.add_le_add I O)))))
 let n:=(A*g+B*f+C₀*e)-(E*c+G*b+H*a)
 have h2:n.natDegree<=1600:=by
  unfold n
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t dg)) (natDegree_mul_le.trans (Nat.add_le_add v S)))) (natDegree_mul_le.trans (Nat.add_le_add j R)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C P)) (natDegree_mul_le.trans (Nat.add_le_add I db)))) (natDegree_mul_le.trans (Nat.add_le_add M O)))))
 let o:=(A*h+B*g+C₀*f+D*e)-(E*d+G*c+H*b+J*a)
 have h3:o.natDegree<=1600:=by
  unfold o
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t T)) (natDegree_mul_le.trans (Nat.add_le_add v dg)))) (natDegree_mul_le.trans (Nat.add_le_add j S)))) (natDegree_mul_le.trans (Nat.add_le_add w R)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C Q)) (natDegree_mul_le.trans (Nat.add_le_add I P)))) (natDegree_mul_le.trans (Nat.add_le_add M db)))) (natDegree_mul_le.trans (Nat.add_le_add N O)))))
 let p:=(B*h+C₀*g+D*f)-(G*d+H*c+J*b)
 have h4:p.natDegree<=1600:=by
  unfold p
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v T)) (natDegree_mul_le.trans (Nat.add_le_add j dg)))) (natDegree_mul_le.trans (Nat.add_le_add w S)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add I Q)) (natDegree_mul_le.trans (Nat.add_le_add M P)))) (natDegree_mul_le.trans (Nat.add_le_add N db)))))
 let q:=(C₀*h+D*g)-(H*d+J*c)
 have h5:q.natDegree<=1600:=by
  unfold q
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add j T)) (natDegree_mul_le.trans (Nat.add_le_add w dg)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add M Q)) (natDegree_mul_le.trans (Nat.add_le_add N P)))))
 let r:=(D*h)-(J*d)
 have h6:r.natDegree<=1600:=by
  unfold r
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add w T)) (natDegree_mul_le.trans (Nat.add_le_add N Q)))
 have z:k=0/\m=0/\n=0/\o=0/\p=0/\q=0/\r=0:=by
  rcases lt_max_iff.mp s with u|u
  ·obtain⟨z6,z5,z4,z3,z2,z1,z0⟩:=bzp U.symm u h6 h5 h4 h3 h2 i W (by
    unfold k m n o p q r
    linear_combination V)
   exact⟨z0,z1,z2,z3,z4,z5,z6⟩
  apply bzp U u W i h2 h3 h4 h5 h6
  unfold k m n o p q r
  linear_combination V
 obtain⟨z0,z1,z2,z3,z4,z5,z6⟩:=z
 unfold k at z0
 unfold m at z1
 unfold n at z2
 unfold o at z3
 unfold p at z4
 unfold q at z5
 unfold r at z6
 linear_combination l^6*z0+l^5*z1+l^4*z2+l^3*z3+l^2*z4+l*z5+z6
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Fq Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma aUJ(i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma cTU[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=cTU i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma recover(p:F[X]):(∑i∈Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private lemma eq9{a b c d l:F[X]}(e:XL a b c d l 1≠0):
 ∃i:ℕ,XL (residue 128 i a) (residue 128 i b) (residue 128 i c) (residue 128 i d) l 1≠0:=by
 by_contra! h
 apply e
 have f:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold XL at f ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,recover] at f
 exact f
private lemma project{A B C₀ D a b c d:F[X]}{i:ℕ}(p e:F[X])
 (h:residue 128 i A=Polynomial.X^i*a^128)
 (j:residue 128 i B=Polynomial.X^i*b^128)
 (k:residue 128 i C₀=Polynomial.X^i*c^128)
 (l:residue 128 i D=Polynomial.X^i*d^128):
 residue 128 i (XL A B C₀ D (p^128) (e^128))=
  Polynomial.X^i*XL (a^128) (b^128) (c^128) (d^128) (p^128) (e^128):=by
 have g (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have f (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold XL
 rw[residue_add,residue_add,residue_add,g,g e,f,f e,
  aUJ,aUJ,aUJ,aUJ,aUJ,aUJ,h,j,k,l]
 ring
lemma cNF[PerfectRing F 2]{A B C₀ D E G H J p e h l y:F[X]}
 (s:Basis l y)
 (Q:e≠0)(w:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (x:A.natDegree<=800)
 (z:B.natDegree<=800)
 (n:C₀.natDegree<=800)
 (C:D.natDegree<=800)
 (I:E.natDegree<=800)
 (N:G.natDegree<=800)
 (O:H.natDegree<=800)
 (P:J.natDegree<=800)
 (m:XL A B C₀ D l 1≠0)
 (t:XL A B C₀ D (p^128) (e^128)*h^128+XL E G H J (p^128) (e^128)=0)
 (r:p*XL A B C₀ D l 1=e*(y*XL A B C₀ D l 1+XL E G H J l 1)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i/\0 < i:=by
 obtain⟨i,hi⟩:=eq9 m
 obtain⟨a,ea,da⟩:=root i A
 obtain⟨b,eb,db⟩:=root i B
 obtain⟨c,ec,dc⟩:=root i C₀
 obtain⟨d,ed,dd⟩:=root i D
 obtain⟨e₁,ee,de⟩:=root i E
 obtain⟨f,ef,df⟩:=root i G
 obtain⟨g,eg,dg⟩:=root i H
 obtain⟨j,ej,dj⟩:=root i J
 let M:=XL (a^128) (b^128) (c^128) (d^128)
 let T:=XL (e₁^128) (f^128) (g^128) (j^128)
 have R:M l 1≠0:=by
  rw[ea,eb,ec,ed] at hi
  intro u
  apply hi
  unfold M XL at u
  unfold XL
  linear_combination Polynomial.X^i*u
 have v:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) t
  have S:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,aUJ,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    S,mul_assoc,<-mul_add] at q
  exact(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have k:XL A B C₀ D l 1*T l 1=XL E G H J l 1*M l 1:=by
  unfold M T
  apply specialize w top x z n C I N O P
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T at v
  linear_combination XL A B C₀ D (p^128) (e^128)*v-
    XL (a^128) (b^128) (c^128) (d^128) (p^128) (e^128)*t
 have o:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ m
  change XL A B C₀ D l 1*_=XL A B C₀ D l 1*_
  linear_combination M l 1*r-e*k
 exact bM0 s (eqr s ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩)
  (eqr s ⟨e₁,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩) R Q o
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end UnitSplitCubic67
section UnitCubicHeight67
section EarlierProof
set_option maxHeartbeats 4600000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Fq Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans(a b c d l x z:F[X]):
 XL a b c d (l*z+x) z=XL a (a*l+b) (a*l^2+c) (XL a b c d l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 unfold XL
 rw[pow_succ (l*z+x) 2,e]
 ring
private lemma back(a b c d l:F[X]):
 XL a (a*l+b) (a*l^2+c) (XL a b c d l 1) l 1=d:=by
 have s:=trans a b c d l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simp only[XL,zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
  mul_zero,zero_add,one_pow,mul_one] at s
 simpa only[XL,one_pow,mul_one] using s.symm
private lemma cYR(a b c d u v w r x z y:F[X]):
 XL (y*a+u) (y*b+v) (y*c+w) (y*d+r) x z=y*XL a b c d x z+XL u v w r x z:=by
 unfold XL
 ring
private lemma c5W{a b c d l:F[X]}(e:l.natDegree=64)
 (h:a.natDegree<=385)(db:b.natDegree<=385)(j:c.natDegree<=385)(k:d.natDegree<=385):
 a.natDegree<=577/\(a*l+b).natDegree<=577/\(a*l^2+c).natDegree<=577 /\
 (XL a b c d l 1).natDegree<=577:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have g:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 refine⟨by omega,?_,?_,?_⟩
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[XL,one_pow,mul_one]
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
lemma translate[PerfectRing F 2](η:BF64 →+* F)
 {a b c d u v w r p e:F[X]}
 (E:e≠0)(t:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (x:a.natDegree<=385)(db:b.natDegree<=385)(z:c.natDegree<=385)(A:d.natDegree<=385)
 (du:u.natDegree<=385)(C:v.natDegree<=385)(D:w.natDegree<=385)(B:r.natDegree<=385)
 (q:d≠0)
 (o:linear η Kl*XL a b c d (linear η Cz*e^128+p^128) (e^128)+
  XL u v w r (linear η Cz*e^128+p^128) (e^128)=0)
 (k:p*d=e*r):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i/\0 < i:=by
 let l:=linear η Cz
 let y:=linear η abh
 let s:=basis η
 have g:=c5W s.dl x db z A
 have j:=c5W s.dl du C D B
 have f {m n:F[X]}(hm:m.natDegree<=577)(hn:n.natDegree<=577):
   (y*m+n).natDegree<=800:=by
  have G:y.natDegree=64:=Kt η abh 6 (by decide) (by decide+kernel)
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply cNF (h:=linear η abF) s E t top
   (g.1.trans (by decide)) (g.2.1.trans (by decide)) (g.2.2.1.trans (by decide)) (g.2.2.2.trans (by decide))
   (f g.1 j.1) (f g.2.1 j.2.1) (f g.2.2.1 j.2.2.1) (f g.2.2.2 j.2.2.2)
 ·rwa[back]
 ·rw[ukN.split η,trans,trans u v w r] at o
  rw[cYR]
  unfold y
  linear_combination o
 rw[cYR,back,back]
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact k
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end EarlierProof
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F]
private def band(d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n/\c<=385/\x.natDegree=d+i*s+c
private lemma top{d s n:ℕ}(q:385<s){a b:F[X]}
 (m:a=0\/∃c:ℕ,c<=385/\a.natDegree=d+(n+1)*s+c)
 (g:band d s n b):band d s (n+1) (a+b):=by
 rcases m with l|⟨c,o,e⟩
 ·rw[l,zero_add]
  rcases g with h|⟨i,v,j,k,f⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,k,f⟩
 have p:b.natDegree<a.natDegree:=by
  rw[e,Nat.succ_mul]
  rcases g with h|⟨i,v,j,k,f⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s j
  omega
 exact .inr ⟨n+1,c,le_rfl,o,(natDegree_add_eq_left_of_natDegree_lt p).trans e⟩
private lemma sizes{a b c d u v:F[X]}{s:ℕ}(f:385<s)(e:u≠0)(g:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (h:a.natDegree<=385)(db:b.natDegree<=385)(j:c.natDegree<=385)(k:d.natDegree<=385):
 band (3*v.natDegree) s 3 (XL a b c d u v):=by
 unfold XL
 rw[add_assoc,add_assoc]
 apply top (n:=2) f
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine⟨_,h,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=1) f
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) g,
    natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=0) f
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,j,?_⟩
  rw[natDegree_mul (mul_ne_zero z e) (pow_ne_zero _ g),natDegree_mul z e,natDegree_pow];omega
 by_cases z:d=0
 ·left;rw[z,zero_mul]
 right;refine⟨0,_,le_rfl,k,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ g),natDegree_pow];omega
private lemma eKm{i m n d a b:ℕ}(g:1<=i)(k:i<=6)(h:m<=3)(j:n<=3)
 (e:a<=385)(f:b<=385)
 (c:16384+(d+m*(1024*i)+a)=d+n*(1024*i)+b):False:=by
 interval_cases i<;>omega
lemma aGu{a b c d A B C₀ D u v h:F[X]}
 (r:u≠0)(s:v≠0)(t:IsCoprime u v)(p:h.natDegree=16384)
 (du:u.natDegree<=7040)(EV:385<u.natDegree)
 (E:a.natDegree<=385)(db:b.natDegree<=385)(G:c.natDegree<=385)(o:d.natDegree<=385)
 (w:A.natDegree<=385)(x:B.natDegree<=385)(y:C₀.natDegree<=385)(C:D.natDegree<=385)
 (f:d≠0)
 (k:h*XL a b c d u v+XL A B C₀ D u v=0)
 (e:∃i:ℕ,u.natDegree=v.natDegree+1024*i/\0 < i):False:=by
 obtain⟨i,di,pos⟩:=e
 have q:h≠0:=by intro z;rw[z,natDegree_zero] at p;omega
 have l:XL a b c d u v≠0:=by
  intro z
  unfold XL at z
  have j:u∣d:=(t.pow_right (n:=3)).dvd_of_dvd_mul_right
   ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination z⟩
  exact(not_le.mpr EV) ((natDegree_le_of_dvd j f).trans o)
 have H:XL A B C₀ D u v≠0:=by
  intro z
  rw[z,add_zero] at k
  exact mul_ne_zero q l k
 obtain⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:385<1024*i) r s di E db G o).resolve_left l
 obtain⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:385<1024*i) r s di w x y C).resolve_left H
 have g:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left k)
 rw[natDegree_mul q l,natDegree_neg,p,ta,tb] at g
 exact eKm pos (by omega) hm hn ha hb g
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end UnitCubicHeight67
section UnitCubicLayer67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Fq Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private lemma eCn{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:385<u.natDegree)(db:b.natDegree<=385)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma eKN{h x y:F[X]}(d:h.natDegree=16384)(dy:y.natDegree<=16383)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma u1A{a b c u v:F[X]}(j:u≠0)(g:IsCoprime u v)
 (du:385<u.natDegree)(db:b.natDegree<=385)(k:c.natDegree<=385)
 (d:VT a b c u v=0):a=0/\b=0/\c=0:=by
 unfold VT at d
 have f:u∣c:=(g.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have h:c=0:=by
  by_contra l
  exact(not_le.mpr du) ((natDegree_le_of_dvd f l).trans k)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ j
  rw[h] at d
  linear_combination d
 obtain⟨aa,bb⟩:=eCn j g du db e
 exact⟨aa,bb,h⟩
lemma bYV[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p a b c d A B C₀ D:F[X]}(f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (M:3200<=S.U.natDegree)(y:S.U.natDegree<=7040)
 (s:a.natDegree<=385)(db:b.natDegree<=385)(n:c.natDegree<=385)(w:d.natDegree<=385)
 (q:A.natDegree<=385)(l:B.natDegree<=385)(m:C₀.natDegree<=385)(r:D.natDegree<=385)
 (g:linear η Kl*XL a b c d S.U (S.e^S.ℓ)+XL A B C₀ D S.U (S.e^S.ℓ)=0)
 (j:p*d=S.e*D):
 a=0/\b=0/\c=0/\d=0/\A=0/\B=0/\C₀=0/\D=0:=by
 let h:=linear η Kl
 let u:=S.U
 let v:=S.e^S.ℓ
 have H:v≠0:=pow_ne_zero _ f.en
 have I:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have x:h.natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 change h*XL a b c d u v+XL A B C₀ D u v=0 at g
 by_cases z:d=0
 ·have C:D=0:=by rw[z,mul_zero] at j;exact(mul_eq_zero.mp j.symm).resolve_left f.en
  have o:h*VT a b c u v+VT A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold XL at g
   unfold VT
   rw[z,C] at g
   linear_combination g
  have k:(VT A B C₀ u v).natDegree<=16383:=by
   have N:u.natDegree<=7040:=y
   have O:v.natDegree<=7040:=by omega
   unfold VT
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have J:(B*u).natDegree<=B.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain⟨ab,de⟩:=eKN x k o
  obtain⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) db n ab
  obtain⟨xx,yy,zz⟩:=u1A f.un f.redU (by omega) l m de
  exact⟨aa,bb,cc,z,xx,yy,zz,C⟩
 exfalso
 have E:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply aGu f.un H f.redU x y (by omega) s db n w q l m r z g
 have G:linear η Kl*XL a b c d (linear η Cz*S.e^128+p^128) (S.e^128)+
   XL A B C₀ D (linear η Cz*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at g
  rwa[f.eu,f.len] at g
 obtain⟨i,di,pos⟩:=translate η f.en E top s db n w q l m r z G j
 exact⟨i,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end EarlierProof
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq R67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma mfc(f:Frame S 128 16384 hiK loK p)
 (A:3200<=S.U.natDegree)(u:S.U.natDegree<=7040)
 (o:max S.e.natDegree p.natDegree<=55)
 {B:ℕ}(c:55+385<=B)(D:¬Witness S B)
 (w:Fin 4->Bool->K[X])(d:∀j i,(w j i).natDegree<=385)
 (g:(∑j:Fin 4,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(3-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 4,(w j true+hiK*w j false)*v^j.val*S.U^(3-j.val))=0 at g
 rw[Fin.sum_univ_four] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^3+
  (w 1 true+hiK*w 1 false)*v^1*S.U^2+(w 2 true+hiK*w 2 false)*v^2*S.U^1+
  (w 3 true+hiK*w 3 false)*v^3*S.U^0=0 at g
 have k:S.U∣w 3 true+hiK*w 3 false:=by
  apply(f.redU.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^2+(w 1 true+hiK*w 1 false)*v*S.U+
   (w 2 true+hiK*w 2 false)*v^2),?_⟩
  change _*v^3=_
  linear_combination g
 have l:p*w 3 false=S.e*w 3 true:=by
  let a:=w 3 true
  let b:=w 3 false
  have q:=d 3 true
  have r:=d 3 false
  change a.natDegree<=385 at q
  change b.natDegree<=385 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans c))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*XL (w 0 false) (w 1 false) (w 2 false) (w 3 false) S.U v+
   XL (w 0 true) (w 1 true) (w 2 true) (w 3 true) S.U v=0:=by
  unfold XL
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7⟩:=bYV ηK f A u
   (d 0 false) (d 1 false) (d 2 false) (d 3 false)
   (d 0 true) (d 1 true) (d 2 true) (d 3 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z4
 ·exact z1
 ·exact z5
 ·exact z2
 ·exact z6
 ·exact z3
 ·exact z7
lemma Frame.luc(f:Frame S 128 16384 hiK loK p)
 (F:3200<=S.U.natDegree)(V:S.U.natDegree<=7040)
 (k n c r B:ℕ)(M:k<=385)(N:n=3)(J:c<=55)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:55+385<=B)(m:0<r)(wa:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have Q:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 by_contra o
 have E:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h P T
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h P T
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact E;exact G
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact Q.le
  have A:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have O (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[O] at q
  subst n
  have z:=mfc f F V (d.trans J) a o w
   (fun _ _=>(arF _).trans M) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)

import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section UnitSplitCubic67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma single {x y a r:F[X]}(b:IsCoprime y x)(dy:1600<y.natDegree)(c:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans c)
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩
private lemma separate {a b c d f g h x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)(i:a.natDegree<=1600)(db:b.natDegree<=1600)(j:c.natDegree<=1600)(k:d.natDegree<=1600)(l:f.natDegree<=1600)(m:g.natDegree<=1600)(o:h.natDegree<=1600)(n:a*x^6+b*x^5*y+c*x^4*y^2+d*x^3*y^3+f*x^2*y^4+g*x*y^5+h*y^6=0):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0:=by
 obtain ⟨za,z⟩:=single (r:=b*x^5+c*x^4*y+d*x^3*y^2+f*x^2*y^3+g*x*y^4+h*y^5) e dy i 6 (by linear_combination n)
 obtain ⟨zb,z⟩:=single (r:=c*x^4+d*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4) e dy db 5 (by linear_combination z)
 obtain ⟨zc,z⟩:=single (r:=d*x^3+f*x^2*y+g*x*y^2+h*y^3) e dy j 4 (by linear_combination z)
 obtain ⟨zd,z⟩:=single (r:=f*x^2+g*x*y+h*y^2) e dy k 3 (by linear_combination z)
 obtain ⟨zf,z⟩:=single (r:=g*x+h*y) e dy l 2 (by linear_combination z)
 obtain ⟨zg,z⟩:=single (r:=h) e dy m 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf,zg,z⟩
lemma specialize {A B C₀ D E G H J a b c d e f g h x y:F[X]}(cp:IsCoprime y x)(aa:1600<max x.natDegree y.natDegree)(r:A.natDegree<=800)(s:B.natDegree<=800)(q:C₀.natDegree<=800)(t:D.natDegree<=800)(v:E.natDegree<=800)(w:G.natDegree<=800)(dH:H.natDegree<=800)(dJ:J.natDegree<=800)(da:a.natDegree<=800)(db:b.natDegree<=800)(dc:c.natDegree<=800)(dd:d.natDegree<=800)(de:e.natDegree<=800)(df:f.natDegree<=800)(dg:g.natDegree<=800)(dh:h.natDegree<=800)(eq:cube A B C₀ D x y*cube e f g h x y=cube E G H J x y*cube a b c d x y)(l:F[X]):
 cube A B C₀ D l 1*cube e f g h l 1=cube E G H J l 1*cube a b c d l 1:=by
 unfold cube at *;let i:=(A*e)-(E*a)
 have h0:i.natDegree<=1600:=by
  unfold i;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r de)) (natDegree_mul_le.trans (Nat.add_le_add v da)))
 let j:=(A*f+B*e)-(E*b+G*a)
 have h1:j.natDegree<=1600:=by
  unfold j;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r df)) (natDegree_mul_le.trans (Nat.add_le_add s de)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v db)) (natDegree_mul_le.trans (Nat.add_le_add w da)))))
 let k:=(A*g+B*f+C₀*e)-(E*c+G*b+H*a)
 have h2:k.natDegree<=1600:=by
  unfold k;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r dg)) (natDegree_mul_le.trans (Nat.add_le_add s df)))) (natDegree_mul_le.trans (Nat.add_le_add q de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v dc)) (natDegree_mul_le.trans (Nat.add_le_add w db)))) (natDegree_mul_le.trans (Nat.add_le_add dH da)))))
 let m:=(A*h+B*g+C₀*f+D*e)-(E*d+G*c+H*b+J*a)
 have h3:m.natDegree<=1600:=by
  unfold m;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r dh)) (natDegree_mul_le.trans (Nat.add_le_add s dg)))) (natDegree_mul_le.trans (Nat.add_le_add q df)))) (natDegree_mul_le.trans (Nat.add_le_add t de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v dd)) (natDegree_mul_le.trans (Nat.add_le_add w dc)))) (natDegree_mul_le.trans (Nat.add_le_add dH db)))) (natDegree_mul_le.trans (Nat.add_le_add dJ da)))))
 let n:=(B*h+C₀*g+D*f)-(G*d+H*c+J*b)
 have h4:n.natDegree<=1600:=by
  unfold n;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add s dh)) (natDegree_mul_le.trans (Nat.add_le_add q dg)))) (natDegree_mul_le.trans (Nat.add_le_add t df)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add w dd)) (natDegree_mul_le.trans (Nat.add_le_add dH dc)))) (natDegree_mul_le.trans (Nat.add_le_add dJ db)))))
 let o:=(C₀*h+D*g)-(H*d+J*c)
 have h5:o.natDegree<=1600:=by
  unfold o;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q dh)) (natDegree_mul_le.trans (Nat.add_le_add t dg)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dH dd)) (natDegree_mul_le.trans (Nat.add_le_add dJ dc)))))
 let p:=(D*h)-(J*d)
 have h6:p.natDegree<=1600:=by
  unfold p;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t dh)) (natDegree_mul_le.trans (Nat.add_le_add dJ dd)))
 have z:i=0/\j=0/\k=0/\m=0/\n=0/\o=0/\p=0:=by
  rcases lt_max_iff.mp aa with u|u
  .obtain ⟨z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h6 h5 h4 h3 h2 h1 h0 (by
    unfold i j k m n o p;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6;unfold i j k m n o p;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩:=z;unfold i at z0;unfold j at z1;unfold k at z2;unfold m at z3;unfold n at z4;unfold o at z5;unfold p at z6;linear_combination l^6*z0+l^5*z1+l^4*z2+l^3*z3+l^2*z4+l*z5+z6
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c;have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7;refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private lemma recover (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k;rw[finsetSum_coeff];simp only[coeff_residue];rw[Finset.sum_ite_eq];exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private lemma pickIndex {a b c d l:F[X]}(f:cube a b c d l 1≠0):
 ∃i:ℕ,cube (residue 128 i a) (residue 128 i b) (residue 128 i c) (residue 128 i d) l 1 ≠ 0:=by
 by_contra! h
 apply f;have e:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold cube at e ⊢;simp only[Finset.sum_add_distrib,<-Finset.sum_mul,recover] at e;exact e
private lemma project {A B C₀ D a b c d:F[X]} {i:ℕ}(p e:F[X])(h:residue 128 i A=Polynomial.X^i*a^128)(j:residue 128 i B=Polynomial.X^i*b^128)(k:residue 128 i C₀=Polynomial.X^i*c^128)(l:residue 128 i D=Polynomial.X^i*d^128):
 residue 128 i (cube A B C₀ D (p^128) (e^128))=
  Polynomial.X^i*cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128):=by
 have g (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have f (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold cube
 rw[residue_add,residue_add,residue_add,g,g e,f,f e,
  filterMul,filterMul,filterMul,filterMul,filterMul,filterMul,h,j,k,l]
 ring
lemma projected [PerfectRing F 2] {A B C₀ D E G H J p e h l y:F[X]}(s:Basis l y)(en:e≠0)(w:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(x:A.natDegree<=800)(z:B.natDegree<=800)(r:C₀.natDegree<=800)(dD:D.natDegree<=800)(dE:E.natDegree<=800)(dG:G.natDegree<=800)(dH:H.natDegree<=800)(dJ:J.natDegree<=800)(k:cube A B C₀ D l 1≠0)(m:cube A B C₀ D (p^128) (e^128)*h^128+cube E G H J (p^128) (e^128)=0)(v:p*cube A B C₀ D l 1=e*(y*cube A B C₀ D l 1+cube E G H J l 1)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i /\ 0 < i:=by
 obtain ⟨i,hi⟩:=pickIndex k;obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨c,ec,dc⟩:=root i C₀;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨e₁,ee,de⟩:=root i E;obtain ⟨f,ef,df⟩:=root i G;obtain ⟨g,eg,dg⟩:=root i H;obtain ⟨j,ej,dj⟩:=root i J;let M:=cube (a^128) (b^128) (c^128) (d^128);let T:=cube (e₁^128) (f^128) (g^128) (j^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea,eb,ec,ed] at hi;intro n;apply hi;unfold M cube at n;unfold cube;linear_combination Polynomial.X^i*n
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) m;have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    rz,mul_assoc,<-mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have o:cube A B C₀ D l 1*T l 1=cube E G H J l 1*M l 1:=by
  unfold M T
  apply specialize w top x z r dD dE dG dH dJ
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T at up
  linear_combination cube A B C₀ D (p^128) (e^128)*up-
    cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128)*m
 have t:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ k;change cube A B C₀ D l 1*_=cube A B C₀ D l 1*_;linear_combination M l 1*v-e*o
 exact jump s (cubeLayer s ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩)
  (cubeLayer s ⟨e₁,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩) mn en t
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end UnitSplitCubic67
section UnitCubicHeight67
section EarlierProof
set_option maxHeartbeats 4600000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans (a b c d l x z:F[X]):
 cube a b c d (l*z+x) z=cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _;unfold cube;rw[pow_succ (l*z+x) 2,e];ring
private lemma back (a b c d l:F[X]):
 cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) l 1=d:=by
 have s:=trans a b c d l l 1;rw[mul_one,CharTwo.add_self_eq_zero] at s
 simp only[cube,zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
  mul_zero,zero_add,one_pow,mul_one] at s
 simpa only[cube,one_pow,mul_one] using s.symm
private lemma along (a b c d u v w r x z y:F[X]):
 cube (y*a+u) (y*b+v) (y*c+w) (y*d+r) x z=y*cube a b c d x z+cube u v w r x z:=by
 unfold cube;ring
private lemma dims {a b c d l:F[X]}(e:l.natDegree=64)(h:a.natDegree<=385)(db:b.natDegree<=385)(i:c.natDegree<=385)(j:d.natDegree<=385):
 a.natDegree<=577 /\ (a*l+b).natDegree<=577 /\ (a*l^2+c).natDegree<=577 /\
 (cube a b c d l 1).natDegree<=577:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have g:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 refine ⟨by omega,?_,?_,?_⟩
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[cube,one_pow,mul_one];apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
lemma translate [PerfectRing F 2](η:BF64 →+* F)
 {a b c d u v w r p e:F[X]}(en:e≠0)(o:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(q:a.natDegree<=385)(db:b.natDegree<=385)(t:c.natDegree<=385)(x:d.natDegree<=385)(du:u.natDegree<=385)(dv:v.natDegree<=385)(dw:w.natDegree<=385)(z:r.natDegree<=385)(aa:d≠0)(j:linear η high5*cube a b c d (linear η low5*e^128+p^128) (e^128)+
  cube u v w r (linear η low5*e^128+p^128) (e^128)=0)(k:p*d=e*r):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i /\ 0 < i:=by
 let l:=linear η low5;let y:=linear η base52;let s:=basis η;have f:=dims s.dl q db t x;have g:=dims s.dl du dv dw z
 have bound {m n:F[X]} (hm:m.natDegree<=577) (hn:n.natDegree<=577):
   (y*m+n).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply projected (h:=linear η top52) s en o top
   (f.1.trans (by decide)) (f.2.1.trans (by decide)) (f.2.2.1.trans (by decide)) (f.2.2.2.trans (by decide))
   (bound f.1 g.1) (bound f.2.1 g.2.1) (bound f.2.2.1 g.2.2.1) (bound f.2.2.2 g.2.2.2)
 .rwa[back]
 .rw[ukN.split η,trans,trans u v w r] at j
  rw[along];unfold y;linear_combination j
 rw[along,back,back];rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact k
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end EarlierProof
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F]
private def band (d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n /\ c<=385 /\ x.natDegree=d+i*s+c
private lemma top {d s n:ℕ}(j:385<s) {a b:F[X]}(f:a=0\/∃c:ℕ,c<=385/\a.natDegree=d+(n+1)*s+c)(e:band d s n b):band d s (n+1) (a+b):=by
 rcases f with eq|⟨c,hc,ea⟩
 .rw[eq,zero_add]
  rcases e with h|⟨i,v,hi,hv,eb⟩
  .exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have g:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul];rcases e with h|⟨i,v,hi,hv,eb⟩
  .rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi;omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt g).trans ea⟩
private lemma sizes {a b c d u v:F[X]} {s:ℕ}(e:385<s)(un:u≠0)(f:v≠0)(j:u.natDegree=v.natDegree+s)(g:a.natDegree<=385)(db:b.natDegree<=385)(h:c.natDegree<=385)(i:d.natDegree<=385):
 band (3*v.natDegree) s 3 (cube a b c d u v):=by
 unfold cube;rw[add_assoc,add_assoc];apply top (n:=2) e
 .by_cases z:a=0
  .left;rw[z,zero_mul]
  right;refine ⟨_,g,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) e
 .by_cases z:b=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) f,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=0) e
 .by_cases z:c=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,h,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ f),natDegree_mul z un,natDegree_pow];omega
 by_cases z:d=0
 .left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,i,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ f),natDegree_pow];omega
private lemma clash {i m n d a b:ℕ}(g:1 <= i)(ui:i<=6)(h:m<=3)(j:n<=3)(e:a<=385)(f:b<=385)(c:16384+(d+m*(1024*i)+a)=d+n*(1024*i)+b):False:=by
 interval_cases i <;>omega
lemma avoid {a b c d A B C₀ D u v h:F[X]}(un:u≠0)(o:v≠0)(s:IsCoprime u v)(k:h.natDegree=16384)(du:u.natDegree<=7040)(big:385<u.natDegree)(da:a.natDegree<=385)(db:b.natDegree<=385)(dc:c.natDegree<=385)(j:d.natDegree<=385)(t:A.natDegree<=385)(w:B.natDegree<=385)(x:C₀.natDegree<=385)(y:D.natDegree<=385)(q:d≠0)(e:h*cube a b c d u v+cube A B C₀ D u v=0)(p:∃i:ℕ,u.natDegree=v.natDegree+1024*i/\0 < i):False:=by
 obtain ⟨i,di,pos⟩:=p;have l:h≠0:=by intro z;rw[z,natDegree_zero] at k;omega
 have f:cube a b c d u v≠0:=by
  intro z;unfold cube at z
  have r:u∣d:=(s.pow_right (n:=3)).dvd_of_dvd_mul_right
    ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd r q).trans j)
 have zz:cube A B C₀ D u v≠0:=by
  intro z;rw[z,add_zero] at e;exact mul_ne_zero l f e
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:385<1024*i) un o di da db dc j).resolve_left f
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:385<1024*i) un o di t w x y).resolve_left zz
 have g:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left e);rw[natDegree_mul l f,natDegree_neg,k,ta,tb] at g;exact clash pos (by omega) hm hn ha hb g
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end UnitCubicHeight67
section UnitCubicLayer67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private lemma pair65 {a b u v:F[X]}(un:u≠0)(c:IsCoprime u v)(d:385<u.natDegree)(db:b.natDegree<=385)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=c.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr d) ((natDegree_le_of_dvd f bn).trans db)
 rw[z,zero_mul,add_zero] at e;exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private lemma gap66 {h x y:F[X]}(b:h.natDegree=16384)(dy:y.natDegree<=16383)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
private lemma u1A {a b c u v:F[X]}(un:u≠0)(f:IsCoprime u v)(h:385<u.natDegree)(db:b.natDegree<=385)(j:c.natDegree<=385)(d:form65 a b c u v=0):a=0/\b=0/\c=0:=by
 unfold form65 at d
 have i:u∣c:=(f.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have g:c=0:=by
  by_contra nz
  exact (not_le.mpr h) ((natDegree_le_of_dvd i nz).trans j)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un;rw[g] at d;linear_combination d
 obtain ⟨aa,bb⟩:=pair65 un f h db e;exact ⟨aa,bb,g⟩
lemma obstruction [PerfectRing F 2](η:BF64 →+* F) {S:Source F}
 {p a b c d A B C₀ D:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)(lo:3200<=S.U.natDegree)(w:S.U.natDegree<=7040)(q:a.natDegree<=385)(db:b.natDegree<=385)(m:c.natDegree<=385)(r:d.natDegree<=385)(n:A.natDegree<=385)(k:B.natDegree<=385)(l:C₀.natDegree<=385)(o:D.natDegree<=385)(g:linear η high5*cube a b c d S.U (S.e^S.ℓ)+cube A B C₀ D S.U (S.e^S.ℓ)=0)(j:p*d=S.e*D):
 a=0/\b=0/\c=0/\d=0/\A=0/\B=0/\C₀=0/\D=0:=by
 let h:=linear η high5;let u:=S.U;let v:=S.e^S.ℓ;have vn:v≠0:=pow_ne_zero _ f.en;have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have s:h.natDegree=16384:=udv η high5 14 uhw.1 uhw.2;change h*cube a b c d u v+cube A B C₀ D u v=0 at g
 by_cases z:d=0
 .have zD:D=0:=by rw[z,mul_zero] at j;exact (mul_eq_zero.mp j.symm).resolve_left f.en
  have x:h*form65 a b c u v+form65 A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold cube at g;unfold form65;rw[z,zD] at g;linear_combination g
  have cap:(form65 A B C₀ u v).natDegree<=16383:=by
   have su:u.natDegree<=7040:=w;have sv:v.natDegree<=7040:=by omega
   unfold form65;apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans
    have hh:(B*u).natDegree<=B.natDegree+u.natDegree:=natDegree_mul_le;omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
  obtain ⟨ab,de⟩:=gap66 s cap x;obtain ⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) db m ab
  obtain ⟨xx,yy,zz⟩:=u1A f.un f.redU (by omega) k l de
  exact ⟨aa,bb,cc,z,xx,yy,zz,zD⟩
 exfalso
 have y:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply avoid f.un vn f.redU s w (by omega) q db m r n k l o z g
 have tr:linear η high5*cube a b c d (linear η low5*S.e^128+p^128) (S.e^128)+
   cube A B C₀ D (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at g;rwa[f.eu,f.len] at g
 obtain ⟨i,di,pos⟩:=translate η f.en y top q db m r n k l o z tr j;exact ⟨i,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end EarlierProof
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw R67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private lemma uD0z (f:Frame S 128 16384 hiK loK p)(s:3200<=S.U.natDegree)(r:S.U.natDegree<=7040)(k:max S.e.natDegree p.natDegree<=55)
 {B:ℕ}(g:55+385<=B)(no:¬Witness S B)(w:Fin 4->Bool->K[X])(c:∀j i,(w j i).natDegree<=385)(d:(∑j:Fin 4,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(3-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 4,(w j true+hiK*w j false)*v^j.val*S.U^(3-j.val))=0 at d;rw[Fin.sum_univ_four] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^3+
  (w 1 true+hiK*w 1 false)*v^1*S.U^2+(w 2 true+hiK*w 2 false)*v^2*S.U^1+
  (w 3 true+hiK*w 3 false)*v^3*S.U^0=0 at d
 have h:S.U∣w 3 true+hiK*w 3 false:=by
  apply (f.redU.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^2+(w 1 true+hiK*w 1 false)*v*S.U+
   (w 2 true+hiK*w 2 false)*v^2),?_⟩
  change _*v^3=_;linear_combination d
 have o:p*w 3 false=S.e*w 3 true:=by
  let a:=w 3 true;let b:=w 3 false;have l:=c 3 true;have db:=c 3 false;change a.natDegree<=385 at l;change b.natDegree<=385 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*cube (w 0 false) (w 1 false) (w 2 false) (w 3 false) S.U v+
   cube (w 0 true) (w 1 true) (w 2 true) (w 3 true) S.U v=0:=by
  unfold cube;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩:=obstruction ηK f s r
   (c 0 false) (c 1 false) (c 2 false) (c 3 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z4
 .exact z1
 .exact z5
 .exact z2
 .exact z6
 .exact z3
 .exact z7
lemma Frame.uBjy (f:Frame S 128 16384 hiK loK p)(lo:3200<=S.U.natDegree)(hi:S.U.natDegree<=7040)(k n c r B:ℕ)(ek:k<=385)(aa:n=3)(ec:c<=55)(a:max S.e.natDegree p.natDegree<=c)(b:55+385<=B)(l:0<r)(ab:r<=128)(high:16384+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0z f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitCubicLayer67

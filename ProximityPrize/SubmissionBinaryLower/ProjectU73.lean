import ProximityPrize.SubmissionBinaryLower.UnitU73
set_option Elab.async false
set_option linter.all false
section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma dHa{x y a r:F[X]}(b:IsCoprime y x)
 (dy:12800<y.natDegree)(c:a.natDegree<=12800)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma hCn{a b c d f x y:F[X]}(e:IsCoprime y x)
 (dy:12800<y.natDegree)
 (g:a.natDegree<=12800)(db:b.natDegree<=12800)(h:c.natDegree<=12800)
 (j:d.natDegree<=12800)(l:f.natDegree<=12800)
 (k:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain⟨za,z⟩:=dHa (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) e dy g 4 (by linear_combination k)
 obtain⟨zb,z⟩:=dHa (r:=c*x^2+d*x*y+f*y^2) e dy db 3 (by linear_combination z)
 obtain⟨zc,z⟩:=dHa (r:=d*x+f*y) e dy h 2 (by linear_combination z)
 obtain⟨zd,zf⟩:=dHa (r:=f) e dy j 1 (by linear_combination z)
 exact⟨za,zb,zc,zd,zf⟩
lemma eh4{A B C₀ D E G a b c d f g x y:F[X]}(H:IsCoprime y x)
 (top:12800<max x.natDegree y.natDegree)
 (o:A.natDegree<=6400)
 (p:B.natDegree<=6400)
 (e:C₀.natDegree<=6400)
 (q:D.natDegree<=6400)
 (r:E.natDegree<=6400)
 (s:G.natDegree<=6400)
 (t:a.natDegree<=6400)
 (db:b.natDegree<=6400)
 (v:c.natDegree<=6400)
 (w:d.natDegree<=6400)
 (C:f.natDegree<=6400)
 (dg:g.natDegree<=6400)
 (I:VT A B C₀ x y*VT d f g x y=VT D E G x y*VT a b c x y)(l:F[X]):
 VT A B C₀ l 1*VT d f g l 1=VT D E G l 1*VT a b c l 1:=by
 unfold VT at *
 let h:=(A*d)-(D*a)
 have J:h.natDegree<=12800:=by
  unfold h
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add o w))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add q t))
 let j:=(A*f+B*d)-(D*b+E*a)
 have K:j.natDegree<=12800:=by
  unfold j
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o C)) (natDegree_mul_le.trans (Nat.add_le_add p w))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q db)) (natDegree_mul_le.trans (Nat.add_le_add r t))))
 let k:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have L:k.natDegree<=12800:=by
  unfold k
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o dg)) (natDegree_mul_le.trans (Nat.add_le_add p C)))) (natDegree_mul_le.trans (Nat.add_le_add e w))))
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q v)) (natDegree_mul_le.trans (Nat.add_le_add r db)))) (natDegree_mul_le.trans (Nat.add_le_add s t))))
 let m:=(B*g+C₀*f)-(E*c+G*b)
 have M:m.natDegree<=12800:=by
  unfold m
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p dg)) (natDegree_mul_le.trans (Nat.add_le_add e C))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r v)) (natDegree_mul_le.trans (Nat.add_le_add s db))))
 let n:=(C₀*g)-(G*c)
 have N:n.natDegree<=12800:=by
  unfold n
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add e dg))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add s v))
 have z:h=0/\j=0/\k=0/\m=0/\n=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain⟨z4,z3,z2,z1,z0⟩:=hCn H.symm u N M L K J (by
    unfold h j k m n
    linear_combination I)
   exact⟨z0,z1,z2,z3,z4⟩
  apply hCn H u J K L M N
  unfold h j k m n
  linear_combination I
 obtain⟨z0,z1,z2,z3,z4⟩:=z
 unfold h at z0
 unfold j at z1
 unfold k at z2
 unfold m at z3
 unfold n at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma aUJ(i:ℕ)(p q:F[X]):
  residue 32 i (p*q^32)=residue 32 i p*q^32:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^32).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 5 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%32=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^32).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 5 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%32≠i by omega),zero_mul]
private lemma cTU[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%32=i
  ·have h:residue 32 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[5]) c
   have d:z^32=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 5
   refine⟨C z*Polynomial.X^(n/32),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/32*32=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(32:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32/\32*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=cTU i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 32 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma project{A B C₀ a b c:F[X]}{i:ℕ}(p e:F[X])
 (d:residue 32 i A=Polynomial.X^i*a^32)
 (f:residue 32 i B=Polynomial.X^i*b^32)
 (g:residue 32 i C₀=Polynomial.X^i*c^32):
 residue 32 i (VT A B C₀ (p^32) (e^32))=Polynomial.X^i*(VT a b c p e)^32:=by
 unfold VT
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul,show (32*2:ℕ)=2*32 by decide,
   pow_mul,pow_mul,aUJ,aUJ,aUJ,aUJ,d,f,g]
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma hCv(a b c p e:F[X]):
 (VT a b c p e)^32=VT (a^32) (b^32) (c^32) (p^32) (e^32):=by
 unfold VT
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma uvW{A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 32 i A≠0\/residue 32 i B≠0:=by
 have a (x:F[X])(nx:x≠0):residue 32 (x.natDegree%32) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 ·exact⟨_,Or.inl (a _ h)⟩
 exact⟨_,Or.inr (a _ h)⟩
private lemma pairD81 (h e p y N T:F[X]) (nn:N≠0)
 (dn:N.derivative=0) (dt:T.derivative=0)
 (rel:p*N=e*(y*N+T)) :
 (((y+h^32)*e+p)*e).derivative=0:=by
 have sq (a:F[X]):(a^2).derivative=0:=by
  rw[derivative_pow];simp [CharTwo.two_eq_zero]
 have pw:(h^32).derivative=0:=by
  rw[show h^32=(h^16)^2 by ring];exact sq _
 have eq:((y+h^32)*e+p)*e*N=e^2*(h^32*N+T):=by
  linear_combination e*rel+CharTwo.two_eq_zero (R:=F[X])*(e^2*y*N)
 have du:=congrArg derivative eq
 have zr:(e^2*(h^32*N+T)).derivative=0:=by
  simp only[derivative_mul,derivative_add,dn,dt,pw,sq,mul_zero,zero_mul,add_zero]
 rw[derivative_mul,dn,mul_zero,add_zero,zr] at du
 exact (mul_eq_zero.mp du).resolve_right nn
lemma ftV[PerfectRing F 2](η:BF64 →+* F)(j:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {A B C₀ D E G p e:F[X]}
 (W:A.natDegree<=6267)(dB:B.natDegree<=6267)(dC:C₀.natDegree<=6267)
 (dD:D.natDegree<=6267)(dE:E.natDegree<=6267)(dG:G.natDegree<=6283)
 (S:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=500))(P:p.natDegree<=1247)(o:e.natDegree<=1202)(H:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧((linear η aFZ*e+p)*e).derivative≠0)(k:808<=max p.natDegree e.natDegree)
 (Q:e≠0)(L:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (s:VT A B C₀ (linear η anF) 1≠0)
 (J:VT A B C₀ (p^32) (e^32)*(linear η aph)^32+VT D E G (p^32) (e^32)=0)
 (C:p*VT A B C₀ (linear η anF) 1=
  e*((linear η akR)*VT A B C₀ (linear η anF) 1+VT D E G (linear η anF) 1)):False:=by
 obtain⟨i,hi⟩:∃i:ℕ,residue 32 i A≠0\/residue 32 i B≠0\/(residue 32 i C₀≠0/\e.natDegree<=500):=by
  rcases S with a|b|⟨c,M⟩
  ·obtain⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact⟨i,h.imp_right Or.inl⟩
  ·obtain⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact⟨i,h.imp_right Or.inl⟩
  obtain⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c)
  exact⟨i,h.elim (fun t=>.inr (.inr ⟨t,M⟩)) (fun t=>.inr (.inr ⟨t,M⟩))⟩
 obtain⟨a,ea,da⟩:=root i A
 obtain⟨b,eb,db⟩:=root i B
 obtain⟨c,ec,dc⟩:=root i C₀
 obtain⟨d,ed,dd⟩:=root i D
 obtain⟨f,ef,df⟩:=root i E
 obtain⟨g,eg,dg⟩:=root i G
 let h:=linear η aph
 let y:=linear η akR
 let l:=linear η anF
 have x:VT a b c p e*h+VT d f g p e=0:=by
  have q:=congrArg (residue 32 i) J
  have U:residue 32 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,aUJ,project _ _ ea eb ec,project _ _ ed ef eg,U,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^5)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have O:=congrArg (fun z:F[X]=>z^(2^5)) x
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^5:ℕ)≠0),show (2^5:ℕ)=32 by decide,
     hCv,hCv] at O
 let N:=VT (a^32) (b^32) (c^32) l 1
 let T:=VT (d^32) (f^32) (g^32) l 1
 have K:VT A B C₀ l 1*T=VT D E G l 1*N:=by
  apply eh4 L top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change VT A B C₀ (p^32) (e^32)*h^32+VT D E G (p^32) (e^32)=0 at J
  linear_combination VT A B C₀ (p^32) (e^32)*O-VT (a^32) (b^32) (c^32) (p^32) (e^32)*J
 have r:p*N=e*(y*N+T):=by
  change p*VT A B C₀ l 1=e*(y*VT A B C₀ l 1+VT D E G l 1) at C
  apply mul_left_cancel₀ s
  change VT A B C₀ l 1*_=VT A B C₀ l 1*_
  linear_combination N*C-e*K
 have R:a≠0\/b≠0\/(c≠0/\e.natDegree<=500):=by
  rcases hi with u|v|⟨w,V⟩
  ·exact .inl (by intro I;apply u;simp[ea,I])
  ·exact .inr (.inl (by intro I;apply v;simp[eb,I]))
  exact .inr (.inr ⟨by intro I;apply w;simp[ec,I],V⟩)
 have m:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(32:ℕ)) (by decide:0<(32:ℕ))).mp L
 have safe:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧(b≠0∨f≠0):=by
  refine H.imp_right (fun w=>⟨w.1,?_⟩)
  by_contra! z
  obtain⟨zb,zf⟩:=z
  have nn:N≠0:=by
   intro zero
   have k0: a^32*l^2+b^32*l+c^32=0:=by simpa only[N,VT,mul_one,one_pow] using zero
   obtain⟨a0,b0,c0⟩:=(u5Y (unt η) a b c).2.2.2.2 k0
   exact R.elim (· a0) (fun k=>k.elim (· b0) (fun j=>j.1 c0))
  have sq (a:F[X]):(a^2).derivative=0:=by
   rw[derivative_pow];simp [CharTwo.two_eq_zero]
  have pn (a:F[X]):(a^32).derivative=0:=by
   rw[show a^32=(a^16)^2 by ring];exact sq _
  apply w.2
  rw[bdT η]
  apply pairD81 _ _ _ _ _ _ nn _ _ r
  ·simp only[N,VT,zb,zero_pow (by decide:32≠0),zero_mul,add_zero,one_pow,mul_one,derivative_add,derivative_mul,pn,sq,mul_zero]
  simp only[T,VT,zf,zero_pow (by decide:32≠0),zero_mul,add_zero,one_pow,mul_one,derivative_add,derivative_mul,pn,sq,mul_zero]
 apply fvn (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η j m Q k P o safe
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R x
 simpa only[N,T,VT,mul_one,one_pow] using r

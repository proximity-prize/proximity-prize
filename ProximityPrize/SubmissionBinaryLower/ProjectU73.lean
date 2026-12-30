import ProximityPrize.SubmissionBinaryLower.UnitU73
set_option Elab.async false
set_option linter.all false
section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem lift67 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:12800<y.natDegree) (da:a.natDegree<=12800) (k:ℕ) (e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem uAD8 {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:12800<y.natDegree)
 (da:a.natDegree<=12800) (db:b.natDegree<=12800) (dc:c.natDegree<=12800)
 (dd:d.natDegree<=12800) (df:f.natDegree<=12800)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=lift67 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=lift67 (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=lift67 (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=lift67 (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
theorem uAXP {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:12800<max x.natDegree y.natDegree)
 (dA:A.natDegree<=6400)
 (dB:B.natDegree<=6400)
 (dC₀:C₀.natDegree<=6400)
 (dD:D.natDegree<=6400)
 (dE:E.natDegree<=6400)
 (dG:G.natDegree<=6400)
 (da:a.natDegree<=6400)
 (db:b.natDegree<=6400)
 (dc:c.natDegree<=6400)
 (dd:d.natDegree<=6400)
 (df:f.natDegree<=6400)
 (dg:g.natDegree<=6400)
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree<=12800:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree<=12800:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree<=12800:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree<=12800:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree<=12800:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0:=by
  rcases lt_max_iff.mp top with u|u
  .obtain ⟨z4,z3,z2,z1,z0⟩:=uAD8 cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uAD8 cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 32 i (p*q^32)=residue 32 i p*q^32:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^32).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 5 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%32=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^32).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 5 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%32≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%32=i
  .have h:residue 32 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[5]) c
   have d:z^32=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 5
   refine ⟨C z*Polynomial.X^(n/32),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/32*32=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(32:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32/\32*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 32 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 32 i A=Polynomial.X^i*a^32)
 (eb:residue 32 i B=Polynomial.X^i*b^32)
 (ec:residue 32 i C₀=Polynomial.X^i*c^32):
 residue 32 i (form65 A B C₀ (p^32) (e^32))=Polynomial.X^i*(form65 a b c p e)^32:=by
 unfold form65
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul, show (32*2:ℕ)=2*32 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem uAHX (a b c p e:F[X]):
 (form65 a b c p e)^32=form65 (a^32) (b^32) (c^32) (p^32) (e^32):=by
 unfold form65
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem uvW {A B:F[X]} (nz:A≠0\/B≠0):
 ∃ i:ℕ,residue 32 i A≠0\/residue 32 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 32 (x.natDegree%32) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 .exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩
def BadConic78 (η:BF64 →+* F) (e p:F[X]):Prop:=
 ∃ M A B C₀:F[X],M≠0 ∧ M.natDegree<=6050 ∧
   (e*linear η high3+p)*M=A^32*(linear η low3)^2+B^32*linear η low3+C₀^32 ∧
   A*p^2+B*p*e+C₀*e^2=0
def Safe78 (η:BF64 →+* F) (e p:F[X]):Prop:=
 (e.natDegree<=560 ∨ e.natDegree+54<=p.natDegree) ∨ ¬BadConic78 η e p
theorem uAiS [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree<=6042) (dB:B.natDegree<=6042) (dC:C₀.natDegree<=6042)
 (dD:D.natDegree<=6042) (dE:E.natDegree<=6042) (dG:G.natDegree<=6058)
 (nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=500)) (dp:p.natDegree<=1202) (de67:e.natDegree<=1202) (safe:Safe78 η e p) (large:768<=max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (live:form65 A B C₀ (linear η low3) 1≠0)
 (eq:form65 A B C₀ (p^32) (e^32)*(linear η rowH)^32+form65 D E G (p^32) (e^32)=0)
 (mix:p*form65 A B C₀ (linear η low3) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η low3) 1+form65 D E G (linear η low3) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 32 i A≠0 \/ residue 32 i B≠0 \/ (residue 32 i C₀≠0/\e.natDegree<=500):=by
  rcases nz with a|b|⟨c,de⟩
  .obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  .obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η low3
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 32 i) eq
  have rz:residue 32 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^5)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^5)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^5:ℕ)≠0),show (2^5:ℕ)=32 by decide,
     uAHX,uAHX] at up
 let N:=form65 (a^32) (b^32) (c^32) l 1
 let T:=form65 (d^32) (f^32) (g^32) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uAXP cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^32) (e^32)*h^32+form65 D E G (p^32) (e^32)=0 at eq
  linear_combination form65 A B C₀ (p^32) (e^32)*up-form65 (a^32) (b^32) (c^32) (p^32) (e^32)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0\/b≠0\/(c≠0/\e.natDegree<=500):=by
  rcases hi with u|v|⟨w,sm⟩
  .exact .inl (by intro zz;apply u;simp [ea,zz])
  .exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(32:ℕ)) (by decide:0<(32:ℕ))).mp cp
 rcases safe with safe|no
 ·apply uAlB (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η block small en large dp de67 safe
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn low
  simpa only[N,T,form65,mul_one,one_pow] using link
 apply no
 have nn0:N≠0:=by
  intro hz
  have L:=u5Y (unt η) a b c
  have zero:=L.2.2.2.2 (by simpa only[N,l,form65,one_pow,mul_one] using hz)
  exact nn.elim (fun t=>t zero.1) (fun t=>t.elim (fun v=>v zero.2.1) (fun v=>v.1 zero.2.2))
 have nd:N.natDegree<=6050:=by
  have dl:l.natDegree=16:=(unt η).dl
  simp only[N,form65,mul_one,one_pow]
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  rw[natDegree_pow]
  omega
 obtain ⟨M,mx⟩:=small.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,link⟩)
 have mn:M≠0:=by intro z;apply nn0;rw[mx,z,mul_zero]
 have md:=natDegree_le_of_dvd (show M∣N from ⟨e,by rw[mul_comm M];exact mx⟩) nn0
 refine ⟨M,a*h+d,b*h+f,c*h+g,mn,md.trans nd,?_,?_⟩
 ·have pl:p*M=y*N+T:=by
   apply mul_left_cancel₀ en
   linear_combination link-p*mx
  rw[high67 η]
  change (e*(y+h^32)+p)*M=(a*h+d)^32*l^2+(b*h+f)^32*l+(c*h+g)^32
  rw[add_mul,mul_right_comm,←mx,pl,plus32,plus32,plus32]
  simp only[N,T,form65,mul_one,one_pow,mul_pow]
  ring_nf
  simp [CharTwo.two_eq_zero]
 unfold form65 at low
 linear_combination low

end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitProject67

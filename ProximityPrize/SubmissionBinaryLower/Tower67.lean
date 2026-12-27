import ProximityPrize.SubmissionBinaryLower.JEnd65
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false

set_option linter.all false

section UnitJConic65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6407SeedResidue
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128∧128*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 128 i A=Polynomial.X^i*a^128)
 (eb:residue 128 i B=Polynomial.X^i*b^128)
 (ec:residue 128 i C₀=Polynomial.X^i*c^128):
 residue 128 i (form65 A B C₀ (p^128) (e^128))=Polynomial.X^i*(form65 a b c p e)^128:=by
 unfold form65
 rw[residue_add,residue_add,←pow_mul,←pow_mul, show (128*2:ℕ)=2*128 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem raise65 (a b c p e:F[X]):
 (form65 a b c p e)^128=form65 (a^128) (b^128) (c^128) (p^128) (e^128):=by
 unfold form65
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem push65 {a b c d f g h p e N T:F[X]} (hn:e≠0)
 (q:form65 a b c p e*h+form65 d f g p e=0) (eq:p*N=e*T):
 (a*h+d)*T^2+(b*h+f)*T*N+(c*h+g)*N^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 hn)
 unfold form65 at q
 linear_combination N^2*q-((a*h+d)*(p*N+e*T)+(b*h+f)*e*N)*eq

private theorem choose65 {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 128 i A≠0∨residue 128 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 128 (x.natDegree%128) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩

theorem minor65 [PerfectRing F 2] (η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree≤453) (dB:B.natDegree≤453) (dC:C₀.natDegree≤453)
 (dD:D.natDegree≤453) (dE:E.natDegree≤453) (dG:G.natDegree≤517)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤4)) (dp:p.natDegree≤65) (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (live:form65 A B C₀ (linear η low5) 1≠0)
 (eq:form65 A B C₀ (p^128) (e^128)*(linear η top52)^128+form65 D E G (p^128) (e^128)=0)
 (mix:p*form65 A B C₀ (linear η low5) 1=
  e*((linear η base52)*form65 A B C₀ (linear η low5) 1+form65 D E G (linear η low5) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 128 i A≠0 ∨ residue 128 i B≠0 ∨ (residue 128 i C₀≠0∧e.natDegree≤4):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=choose65 (B:=B) (.inl a)
   exact ⟨i,by tauto⟩
  ·obtain ⟨i,h⟩:=choose65 (A:=A) (.inr b)
   exact ⟨i,by tauto⟩
  obtain ⟨i,h⟩:=choose65 (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,by tauto⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η top52
 let y:=linear η base52
 let l:=linear η low5
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^7)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^7)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^7:ℕ)≠0),show (2^7:ℕ)=128 by decide,
     raise65,raise65] at up
 let N:=form65 (a^128) (b^128) (c^128) l 1
 let T:=form65 (d^128) (f^128) (g^128) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply specialize65 cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^128) (e^128)*h^128+form65 D E G (p^128) (e^128)=0 at eq
  linear_combination form65 A B C₀ (p^128) (e^128)*up-form65 (a^128) (b^128) (c^128) (p^128) (e^128)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0:=by
  by_contra! z
  have w:residue 128 i C₀≠0∧e.natDegree≤4:=by simpa [ea,eb,z.1,z.2] using hi
  have cn:c≠0:=by intro zz;apply w.1;simp [ec,zz]
  apply end65 η cn en dp w.2
  ·simpa only[N,T,y,l,form65,z.1,z.2,zero_pow (by decide:(128:ℕ)≠0),zero_mul,
    zero_add,one_pow,mul_one] using link
  simpa only[form65,h,z.1,z.2,zero_mul,zero_add] using low
 apply reject65 (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn
 have out:=push65 en low link
 simp only[N,T,form65,mul_one,one_pow] at out
 exact out
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end EarlierProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem gap65 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree≤9000)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree≤325) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem translate65 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F)
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (eu:u=linear η low5*e^128+p^128)
 (dA:A.natDegree≤325) (dB:B.natDegree≤325) (dC:C₀.natDegree≤325)
 (dD:D.natDegree≤325) (dE:E.natDegree≤325) (dG:G.natDegree≤325)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤4)) (dp:p.natDegree≤65) (cn:C₀≠0)
 (eq:linear η high5*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree≤64:=linear_degree_le η base52 6 (by decide)
 have dl:l.natDegree≤64:=linear_degree_le η low5 6 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree≤325) (db:b.natDegree≤325) (dc:c.natDegree≤325):
    (a*l^2+b*l+c).natDegree≤453:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree≤453:=bound A B C₀ dA dB dC
 have dw:W.natDegree≤453:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree≤453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree≤453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree≤517:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply minor65 η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp en cp top
 ·exact ident.symm ▸ cn
 ·rw[Narrow52.split η] at eq
  change (y+h^128)*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0 at eq
  change u=l*e^128+p^128 at eu
  rw[eu] at eq
  change form65 A B V (p^128) (e^128)*h^128+form65 (D+A*y) (E+B*y) (W+V*y) (p^128) (e^128)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix

private theorem gap66 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree≤16383)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem separate66 {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree≤325) (dc:c.natDegree≤325)
 (eq:form65 a b c u v=0):a=0∧b=0∧c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩

theorem conic65 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (bottom:5568≤S.U.natDegree) (hi:S.U.natDegree≤8384)
 (dA:A.natDegree≤325) (dB:B.natDegree≤325) (dC:C₀.natDegree≤325)
 (dD:D.natDegree≤325) (dE:E.natDegree≤325) (dG:G.natDegree≤325)
 (eq:linear η high5*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0∧B=0∧C₀=0∧D=0∧E=0∧G=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=linear_degree η high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases lo:7488≤S.U.natDegree
 case neg =>
  have cap:(form65 D E G u v).natDegree≤16383:=by
   have su:u.natDegree<7488:=by unfold u;omega
   have sv:v.natDegree<7488:=by omega
   unfold form65
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have h:(E*u).natDegree≤E.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap66 dh cap eq
  obtain ⟨aa,bb,cc⟩:=separate66 f.un f.redU (by omega) dB dC ab
  obtain ⟨dd,ee,gg⟩:=separate66 f.un f.redU (by omega) dE dG de
  exact ⟨aa,bb,cc,dd,ee,gg⟩
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree≤9000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap65 dh cap rel
  obtain ⟨za,zb⟩:=pair65 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair65 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0∨B≠0∨(C₀≠0∧S.e.natDegree≤4):=by
  by_cases sm:S.e.natDegree≤4
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0∨B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:325<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair65 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair65 vn f.redU.symm cut dE w
  exact z (gap65 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1200<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply translate65 (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end UnitJConic65

section UnitTower67
section EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def rowU:List BF64:=[elt 1303618024835544134,elt 5684479608514716914,elt 14794250692487772167,elt 3932708424563777137,elt 14419344604273111850,elt 17767548665829407787]
def rowV:List BF64:=[elt 15280965353600664308,elt 16603442231987070788,elt 1915903065863907817,elt 12016253143573823205,elt 7214403359884645075]
def rowZ:List BF64:=[elt 14301461738089283277,elt 5492276394380966289,elt 13628259470826628925,elt 14971874567122902241]
private theorem lowSplit : B6444Field.sq low5=plus (plus rowU (B6444Field.scale (elt 7912219416426136313) low5)) (B6444Field.shift 7 [elt 18433010755362860723]):=by decide +kernel
private theorem midSplit : B6444Field.sq rowU=plus (plus rowV (B6444Field.scale (elt 1387671194695260064) low5)) (B6444Field.scale (elt 13754472596262200021) rowU):=by decide +kernel
private theorem topSplit : base52=plus (plus (plus (B6444Field.scale (elt 12569172795180910173) low5) (B6444Field.scale (elt 11811154227172110532) rowU)) (B6444Field.scale (elt 10876024392548676657) rowV)) rowZ:=by decide +kernel

structure Basis (l y:F[X]) where
 u : F[X]
 v : F[X]
 z : F[X]
 q : F[X]
 a : F
 b : F
 c : F
 d : F
 e : F
 g : F
 dl : l.natDegree=64
 du : u.natDegree=32
 dv : v.natDegree=16
 dz : z.natDegree=8
 low : l^2=u+C a*l+q^128
 mid : u^2=v+C b*l+C c*u
 top : y=C d*l+C e*u+C g*v+z

def basis (η:BF64 →+* F):Basis (linear η low5) (linear η base52) where
 u:=linear η rowU
 v:=linear η rowV
 z:=linear η rowZ
 q:=linear η [elt 18433010755362860723]
 a:=η (elt 7912219416426136313)
 b:=η (elt 1387671194695260064)
 c:=η (elt 13754472596262200021)
 d:=η (elt 12569172795180910173)
 e:=η (elt 11811154227172110532)
 g:=η (elt 10876024392548676657)
 dl:=linear_degree η low5 6 degreeCheck67low5.1 degreeCheck67low5.2
 du:=linear_degree η rowU 5 (by decide) (by decide +kernel)
 dv:=linear_degree η rowV 4 (by decide) (by decide +kernel)
 dz:=linear_degree η rowZ 3 (by decide) (by decide +kernel)
 low:=by
  unfold linear
  rw[←lsq,lowSplit,lplus,lplus,lscale,lshift]
  rfl
 mid:=by
  unfold linear
  rw[←lsq,midSplit,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  unfold linear
  conv => lhs;rw[topSplit,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end EarlierProof

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def Flat (a:F[X]):Prop:=∃p:F[X],a=p^128
def Layer (P:F[X]→Prop) (u b:F[X]):Prop:=∃p q:F[X],P p ∧ P q ∧ b=p+q*u

structure Closed (P:F[X]→Prop):Prop where
 zero:P 0
 add:∀{a b},P a→P b→P (a+b)
 sc:∀{a b},P a→Flat b→P (a*b)

theorem flatClosed:Closed (Flat (F:=F)):=by
 constructor
 ·exact ⟨0,by simp⟩
 ·rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
 exact ⟨a*b,(mul_pow _ _ _).symm⟩

namespace Closed
variable {P:F[X]→Prop} (h:Closed P) {x u:F[X]}
include h
theorem lift (hx:P x) (u:F[X]):Layer P u x:=⟨x,0,hx,h.zero,by ring⟩
theorem times (hx:P x) (u:F[X]):Layer P u (x*u):=⟨0,x,h.zero,hx,by ring⟩
theorem layer (u:F[X]):Closed (Layer P u):=by
 constructor
 ·exact h.lift h.zero u
 ·rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨a+c,b+d,h.add ha hc,h.add hb hd,by ring⟩
 rintro _ t ⟨a,b,ha,hb,rfl⟩ ht
 exact ⟨a*t,b*t,h.sc ha ht,h.sc hb ht,by ring⟩
theorem scale [PerfectRing F 2] (hx:P x) (a:F):P (C a*x):=by
 rw[mul_comm]
 apply h.sc hx
 let b:=((frobeniusEquiv F 2).symm^[7]) a
 have hba:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7
 exact ⟨C b,by rw[←map_pow,hba]⟩
end Closed

def Spaced (P:F[X]→Prop) (d:ℕ):Prop:=∀{p},P p → d∣p.natDegree
theorem flatSpaced:Spaced (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩
 rw[natDegree_pow]
 exact dvd_mul_right _ _
theorem Spaced.down {P:F[X]→Prop} {d:ℕ} (hd:0<d)
 (h:Spaced P (2*d)) (u:F[X]) (du:u.natDegree=d):Spaced (Layer P u) d:=by
 rintro _ ⟨a,b,ha,hb,rfl⟩
 obtain ⟨x,hx⟩:=h ha
 obtain ⟨y,hy⟩:=h hb
 by_cases z:b=0
 ·rw[z,zero_mul,add_zero,hx]
  exact ⟨2*x,by ring⟩
 have nu:u≠0:=by intro eq;rw[eq,natDegree_zero] at du;omega
 have db:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z nu,du,hy];ring
 have da:a.natDegree=d*(2*x):=by rw[hx];ring
 have ne:a.natDegree≠(b*u).natDegree:=by
  rw[da,db]
  exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left hd e;omega
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,db];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt gt,da];exact dvd_mul_right _ _

variable {l y:F[X]} (s:Basis l y)
abbrev L1 (l:F[X]):F[X]→Prop:=Layer Flat l
abbrev L2 {l y:F[X]} (s:Basis l y):F[X]→Prop:=Layer (L1 l) s.u
abbrev L3 {l y:F[X]} (s:Basis l y):F[X]→Prop:=Layer (L2 s) s.v
theorem close1 (l:F[X]):Closed (L1 l):=flatClosed.layer l
theorem close2:Closed (L2 s):=(close1 l).layer s.u
theorem close3:Closed (L3 s):=(close2 s).layer s.v
theorem spaced2:Spaced (L2 s) 32:=
 Spaced.down (d:=32) (by decide) (Spaced.down (d:=64) (by decide) flatSpaced l s.dl) s.u s.du
theorem spaced3:Spaced (L3 s) 16:=Spaced.down (d:=16) (by decide) (spaced2 s) s.v s.dv

variable [PerfectRing F 2]
theorem firstSquare {a:F[X]} (ha:L1 l a):L2 s (a*l^2):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩
 have hh:=close1 l
 have h2:=close2 s
 have L:L2 s ((c+d*l)*l):=by
  have m:=hh.add (flatClosed.times hc l)
    (hh.add (hh.scale (flatClosed.times hd l) s.a)
      (flatClosed.lift (flatClosed.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert h2.add (hh.lift m s.u) (hh.times (flatClosed.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact h2.add (h2.add (hh.times T s.u) (h2.scale L s.a))
  (hh.lift (hh.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)

theorem firstL {a:F[X]} (ha:L1 l a):L2 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_assoc,←sq]
 exact (close2 s).add ((close1 l).lift (flatClosed.times hc l) s.u)
   (firstSquare s (flatClosed.lift hd l))

theorem secondU {a:F[X]} (ha:L2 s a):L3 s (a*s.u):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have h1:=close1 l
 have h2:=close2 s
 have h3:=close3 s
 rw[add_mul,mul_assoc,←sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact h3.add (h2.lift (h1.times hc s.u) s.v)
  (h3.add (h3.add (h2.times (h1.lift hd s.u) s.v)
   (h2.lift (h2.scale (firstL s hd) s.b) s.v))
    (h2.lift (h2.scale (h1.times hd s.u) s.c) s.v))

theorem secondL {a:F[X]} (ha:L2 s a):L3 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_right_comm d s.u l]
 exact (close3 s).add ((close2 s).lift (firstL s hc) s.v) (secondU s (firstL s hd))

def cube (a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
theorem cubeLayer {a b c d:F[X]} (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d):
 L2 s (cube a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,hb,ha,rfl⟩
 have n:L1 l (d+c*l):=⟨_,_,hd,hc,rfl⟩
 convert (close2 s).add (firstSquare s m) ((close1 l).lift n s.u) using 1
 unfold cube
 ring

theorem shiftLayer {n t:F[X]} (hn:L2 s n) (ht:L2 s t):
 ∃b:F[X],L3 s b ∧ y*n+t=s.z*n+b:=by
 have h:=close3 s
 refine ⟨_,h.add (h.add (h.add (h.scale (secondL s hn) s.d)
  (h.scale (secondU s hn) s.e)) (h.scale ((close2 s).times hn s.v) s.g))
  ((close2 s).lift ht s.v),?_⟩
 linear_combination n*s.top

theorem jump {n t p e:F[X]} (hn:L2 s n) (ht:L2 s t)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+t)):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=shiftLayer s hn ht
 have zn:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul zn nn,s.dz]
 have dn:32∣n.natDegree:=spaced2 s hn
 have db:16∣b.natDegree:=spaced3 s hb
 have ne:(s.z*n).natDegree≠b.natDegree:=by omega
 have step:8∣(s.z*n+b).natDegree ∧ 8+n.natDegree≤(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end UnitTower67

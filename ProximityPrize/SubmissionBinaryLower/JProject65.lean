import ProximityPrize.SubmissionBinaryLower.JEnd65
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option linter.all false

set_option Elab.async false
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

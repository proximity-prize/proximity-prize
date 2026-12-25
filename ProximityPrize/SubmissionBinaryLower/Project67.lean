import ProximityPrize.SubmissionBinaryLower.Map67
import ProximityPrize.SubmissionBinaryLower.Quart67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6407SeedResidue
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64∧64*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 64 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 64 i A=Polynomial.X^i*a^64)
 (eb:residue 64 i B=Polynomial.X^i*b^64)
 (ec:residue 64 i C₀=Polynomial.X^i*c^64):
 residue 64 i (form65 A B C₀ (p^64) (e^64))=Polynomial.X^i*(form65 a b c p e)^64:=by
 unfold form65
 rw[residue_add,residue_add,←pow_mul,←pow_mul, show (64*2:ℕ)=2*64 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem raise67 (a b c p e:F[X]):
 (form65 a b c p e)^64=form65 (a^64) (b^64) (c^64) (p^64) (e^64):=by
 unfold form65
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem choose65 {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 64 i A≠0∨residue 64 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩

theorem minor67 [PerfectRing F 2] (η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree≤1409) (dB:B.natDegree≤1409) (dC:C₀.natDegree≤1409)
 (dD:D.natDegree≤1409) (dE:E.natDegree≤1409) (dG:G.natDegree≤1441)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3200<max (p^64).natDegree (e^64).natDegree)
 (live:form65 A B C₀ (linear η lowIndex4) 1≠0)
 (eq:form65 A B C₀ (p^64) (e^64)*(linear η rowH)^64+form65 D E G (p^64) (e^64)=0)
 (mix:p*form65 A B C₀ (linear η lowIndex4) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η lowIndex4) 1+form65 D E G (linear η lowIndex4) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 64 i A≠0 ∨ residue 64 i B≠0 ∨ (residue 64 i C₀≠0∧e.natDegree≤21):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=choose65 (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  ·obtain ⟨i,h⟩:=choose65 (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=choose65 (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η lowIndex4
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 64 i) eq
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide,
     raise67,raise67] at up
 let N:=form65 (a^64) (b^64) (c^64) l 1
 let T:=form65 (d^64) (f^64) (g^64) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply specialize67 cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^64) (e^64)*h^64+form65 D E G (p^64) (e^64)=0 at eq
  linear_combination form65 A B C₀ (p^64) (e^64)*up-form65 (a^64) (b^64) (c^64) (p^64) (e^64)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0∨(c≠0∧e.natDegree≤21):=by
  rcases hi with u|v|⟨w,sm⟩
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  ·exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp cp
 apply reject67 (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η small en large dp de67
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn low
 simpa only[N,T,form65,mul_one,one_pow] using link
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67

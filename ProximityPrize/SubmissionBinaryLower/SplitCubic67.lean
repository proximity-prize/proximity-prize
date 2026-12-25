import ProximityPrize.SubmissionBinaryLower.SixTerms67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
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


private theorem recover (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem pickIndex {a b c d l:F[X]} (live:cube a b c d l 1≠0):
 ∃i:ℕ,cube (residue 128 i a) (residue 128 i b) (residue 128 i c) (residue 128 i d) l 1 ≠ 0:=by
 by_contra! h
 apply live
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold cube at eq ⊢
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,recover] at eq
 exact eq

private theorem project {A B C₀ D a b c d:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 128 i A=Polynomial.X^i*a^128)
 (eb:residue 128 i B=Polynomial.X^i*b^128)
 (ec:residue 128 i C₀=Polynomial.X^i*c^128)
 (ed:residue 128 i D=Polynomial.X^i*d^128):
 residue 128 i (cube A B C₀ D (p^128) (e^128))=
  Polynomial.X^i*cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128):=by
 have twice (u:F[X]):(u^128)^2=(u^2)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 have triple (u:F[X]):(u^128)^3=(u^3)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 unfold cube
 rw[residue_add,residue_add,residue_add,twice,twice e,triple,triple e,
  filterMul,filterMul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec,ed]
 ring

theorem projected [PerfectRing F 2] {A B C₀ D E G H J p e h l y:F[X]}
 (s:Basis l y)
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA:A.natDegree≤800)
 (dB:B.natDegree≤800)
 (dC₀:C₀.natDegree≤800)
 (dD:D.natDegree≤800)
 (dE:E.natDegree≤800)
 (dG:G.natDegree≤800)
 (dH:H.natDegree≤800)
 (dJ:J.natDegree≤800)

 (live:cube A B C₀ D l 1≠0)
 (eq:cube A B C₀ D (p^128) (e^128)*h^128+cube E G H J (p^128) (e^128)=0)
 (mix:p*cube A B C₀ D l 1=e*(y*cube A B C₀ D l 1+cube E G H J l 1)):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 obtain ⟨i,hi⟩:=pickIndex live
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨e₁,ee,de⟩:=root i E
 obtain ⟨f,ef,df⟩:=root i G
 obtain ⟨g,eg,dg⟩:=root i H
 obtain ⟨j,ej,dj⟩:=root i J

 let M:=cube (a^128) (b^128) (c^128) (d^128)
 let T:=cube (e₁^128) (f^128) (g^128) (j^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea,eb,ec,ed] at hi
  intro hz
  apply hi
  unfold M cube at hz
  unfold cube
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    rz,mul_assoc,←mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have parallelEq:cube A B C₀ D l 1*T l 1=cube E G H J l 1*M l 1:=by
  unfold M T
  apply specialize cp top dA dB dC₀ dD dE dG dH dJ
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
    cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ live
  change cube A B C₀ D l 1*_=cube A B C₀ D l 1*_
  linear_combination M l 1*mix-e*parallelEq
 exact jump s (cubeLayer s ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩)
  (cubeLayer s ⟨e₁,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩) mn en link
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67

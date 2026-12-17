import ProximityPrize.SubmissionBinaryLower.JTop52
import ProximityPrize.SubmissionBinaryLower.SeedResidue6407

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section


namespace Narrow52
variable {F:Type} [Field F]


open B6407SeedResidue
variable [CharP F 2]

private theorem filterMul (i:ℕ) (p q:F[X]):
    residue 128 i (p*q^128)=residue 128 i p*q^128:=by
  ext n
  rw [coeff_residue,coeff_mul,coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u,v⟩ mem
    have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z:(q^128).coeff v=0
    · rw [z,mul_zero,mul_zero]
    obtain ⟨k,hk,_⟩:=support_pow q 7 v z
    norm_num at hk
    rw [coeff_residue,ite_eq_left (show u%128=i by omega)]
  symm
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  · rw [z,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 v z
  norm_num at hk
  rw [coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]

private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ea⟩:=hp
    obtain ⟨b,eb⟩:=hq
    exact ⟨a+b,by rw [residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c =>
    by_cases eq:n%128=i
    · have h:residue 128 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        · subst j;simp [coeff_residue,eq]
        simp [coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[7]) c
      have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
      refine ⟨C z*Polynomial.X^(n/128),?_⟩
      rw [h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
        show i+n/128*128=n by omega]
    refine ⟨0,?_⟩
    rw [zero_pow (by decide : (128:ℕ)≠0),mul_zero]
    ext j
    by_cases k:n=j
    · subst j;simp [coeff_residue,eq]
    simp [coeff_residue,coeff_monomial,k]

private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128 ∧ 128*q.natDegree≤p.natDegree:=by
  obtain ⟨q,e⟩:=rootAux i p
  refine ⟨q,e,?_⟩
  by_cases zero:q=0
  · simp [zero]
  have bound:(residue 128 i p).natDegree≤p.natDegree:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
  rw [e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
    natDegree_X_pow,natDegree_pow] at bound
  omega

private theorem stratum {A B W p h a b w:F[X]} {i:ℕ}
    (_dA:A.natDegree≤600) (dB:B.natDegree≤600) (dW:W.natDegree≤2048) (dh:h.natDegree=128)
    (e:A*h^128+B=W*p^128)
    (ea:residue 128 i A=Polynomial.X^i*a^128) (eb:residue 128 i B=Polynomial.X^i*b^128)
    (ew:residue 128 i W=Polynomial.X^i*w^128)
    (db:128*b.natDegree≤B.natDegree) (dw:128*w.natDegree≤W.natDegree):
    a*h+b=w*p ∧ w^128*A=W*a^128 ∧ w^128*B=W*b^128:=by
  have sm:=congrArg (residue 128 i) e
  rw [residue_add,filterMul,filterMul,ea,eb,ew,mul_assoc,mul_assoc,←mul_add] at sm
  have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) sm
  have r:a*h+b=w*p:=by
    have pe:(a*h+b)^(2^7)=(w*p)^(2^7):=by
      rw [add_pow_char_pow _ _ 2,mul_pow,mul_pow]
      exact s
    have z:(a*h+b-w*p)^(2^7)=0:=by rw [sub_pow_char_pow _ _ 7,pe,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  have id:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
    linear_combination w^128*e-W*s
  have t:w^128*A=W*a^128:=by
    by_contra hn
    have hn':h≠0:=by intro zz;rw [zz,natDegree_zero] at dh;omega
    have top:16384≤((w^128*A-W*a^128)*h^128).natDegree:=by
      rw [natDegree_mul (sub_ne_zero.mpr hn) (pow_ne_zero _ hn'),natDegree_pow,dh]
      omega
    rw [id] at top
    have small: (W*b^128-w^128*B).natDegree≤2648:=by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        rw [natDegree_pow]
        omega
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
      omega
    omega
  rw [t,sub_self,zero_mul] at id
  exact ⟨r,t,(sub_eq_zero.mp id.symm).symm⟩


private theorem obstruction [PerfectRing F 2]
    {A B C₀ D W p e y h l:F[X]}
    (dA:A.natDegree≤600) (dB:B.natDegree≤600) (dC:C₀.natDegree≤600) (dD:D.natDegree≤600)
    (dW:W.natDegree≤2048) (dh:h.natDegree=128) (an:A≠0) (wn:W≠0)
    (e₁:A*h^128+C₀=W*e^128) (e₂:B*h^128+D=W*p^128)
    (mix:(e*y+p)*(A*l+B)=e*(C₀*l+D))
    (sh:BitForm h) (sy:BitForm y) (sl:BitForm l) (nz:(h*y*l).coeff 112≠0):False:=by
  let i:=A.natDegree%128
  obtain ⟨a,ea,da⟩:=root i A
  obtain ⟨b,eb,db⟩:=root i B
  obtain ⟨c,ec,dc⟩:=root i C₀
  obtain ⟨d,ed,dd⟩:=root i D
  obtain ⟨w,ew,dw⟩:=root i W
  have nz₁:a≠0:=by
    intro z
    have top:A.coeff A.natDegree≠0:=leadingCoeff_ne_zero.mpr an
    have eq: (residue 128 i A).coeff A.natDegree=A.coeff A.natDegree:=by
      rw [coeff_residue,ite_eq_left rfl]
    rw [ea,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero,coeff_zero] at eq
    exact top eq.symm
  obtain ⟨x₁,x₂,x₃⟩:=stratum dA dC dW dh e₁ ea ec ew dc dw
  obtain ⟨y₁,y₂,y₃⟩:=stratum dB dD dW dh e₂ eb ed ew dd dw
  apply incompatible (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
    (by omega) nz₁ sh sy sl nz
  rw [x₁,y₁]
  apply mul_left_cancel₀ wn
  linear_combination w*w^128*mix - w*(e*y+p)*l*x₂ - w*(e*y+p)*y₂ + w*e*l*x₃ + w*e*y₃


theorem projected [PerfectRing F 2] (η:BF64 →+* F)
    {A B C₀ D W p e U:F[X]}
    (dA:A.natDegree≤390) (dB:B.natDegree≤390) (dC:C₀.natDegree≤390) (dD:D.natDegree≤390)
    (de:121≤e.natDegree) (an:A≠0) (wn:W≠0) (en:e≠0)
    (e₁:A*linear η high5+C₀=W*e^128) (e₂:B*linear η high5+D=W*U)
    (eu:U=linear η low5*e^128+p^128) (mix:p*B=e*D):False:=by
  have dW:W.natDegree≤2048:=by
    have dl:(A*linear η high5+C₀).natDegree≤390+16384:=by
      apply (natDegree_add_le _ _).trans
      exact max_le (natDegree_mul_le.trans (Nat.add_le_add dA (linear_degree_le η high5 14
        (by decide)))) (by omega)
    rw [e₁,natDegree_mul wn (pow_ne_zero _ en),natDegree_pow] at dl
    omega
  let y:=linear η base52
  let h:=linear η top52
  let l:=linear η low5
  have dy:y.natDegree≤64:=linear_degree_le η base52 6 (by decide)
  have dh:h.natDegree=128:=linear_degree η top52 7 (by decide) (by decide +kernel)
  have dl:l.natDegree≤64:=linear_degree_le η low5 6 (by decide)
  have dB':(B-A*l).natDegree≤454:=(natDegree_sub_le _ _).trans (max_le (by omega)
    (natDegree_mul_le.trans (Nat.add_le_add dA dl)))
  have dC':(C₀+A*y).natDegree≤454:=(natDegree_add_le _ _).trans (max_le (by omega)
    (natDegree_mul_le.trans (Nat.add_le_add dA dy)))
  have dD':(D-C₀*l+(B-A*l)*y).natDegree≤600:=by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_
    · exact natDegree_mul_le.trans ((Nat.add_le_add dC dl).trans (by decide))
    exact natDegree_mul_le.trans ((Nat.add_le_add dB' dy).trans (by decide))
  rw [split η] at e₁ e₂
  change A*(y+h^128)+C₀=W*e^128 at e₁
  change B*(y+h^128)+D=W*U at e₂
  change U=l*e^128+p^128 at eu
  rw [eu] at e₂
  apply obstruction (A:=A) (B:=B-A*l) (C₀:=C₀+A*y) (D:=D-C₀*l+(B-A*l)*y)
    (e:=e) (p:=p) (by omega) (by omega) (by omega) dD' dW dh an wn
    _ _ _ (topBits η) (baseBits η) (lowBits η) (nonzero η)
  · linear_combination e₁
  · linear_combination e₂-l*e₁
  linear_combination mix


end Narrow52
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

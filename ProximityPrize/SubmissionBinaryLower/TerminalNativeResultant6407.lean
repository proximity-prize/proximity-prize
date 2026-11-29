import ProximityPrize.SubmissionBinaryLower.RegularMissNative6407
import ProximityPrize.SubmissionBinaryLower.ExteriorNativePoints6407
set_option Elab.async false

-- merged module TerminalResultant6407
section Merged_TerminalResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

section Ring
variable {R : Type*} [CommRing R] 

/-- An even quartic in the ordinate. -/
noncomputable def quartic (a b c : R) : R[X] := C a*X^4+C b*X^2+C c

theorem quartic_degree (a b c : R) : (quartic a b c).natDegree≤4 := by
  unfold quartic
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_C_mul_X_pow_le a 4) ((natDegree_C_mul_X_pow_le b 2).trans (by decide))
  · simp

private def block (a b c A B D : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![D,0,c,0],![B,D,b,c],![A,B,a,b],![0,A,0,a]]

private def order8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
  invFun i := if i.val % 2 = 0 then Sum.inl ⟨i.val/2,by omega⟩
    else Sum.inr ⟨i.val/2,by omega⟩
  left_inv := by rintro (i|i) <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private theorem block_exact (a b c A B D : R) :
    Matrix.reindex order8.symm order8.symm
      (Polynomial.sylvester (quartic a b c) (quartic A B D) 4 4)=
      Matrix.fromBlocks (block a b c A B D) 0 0 (block a b c A B D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks,order8,
      Polynomial.sylvester,Fin.addCases,block,quartic,Matrix.of_apply,coeff_C_mul_X_pow,
      coeff_add,coeff_C,Set.mem_Icc]

variable [CharP R 2]

private theorem block_det (a b c A B D : R) :
    (block a b c A B D).det=(a*D+c*A)^2+(a*B+b*A)*(b*D+c*B) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,block,Matrix.of_apply,
    show Fin.succAbove (2:Fin 4) (2:Fin 3)=3 by decide]
  have htwo : (2:R)=0 := CharP.cast_eq_zero R 2
  linear_combination -htwo*(a*b*B*D+2*a*c*A*D+b*c*A*B)

theorem even_quartic_resultant (a b c A B D : R) :
    resultant (quartic a b c) (quartic A B D) 4 4=
      ((a*D+c*A)^2+(a*B+b*A)*(b*D+c*B))^2 := by
  rw [resultant,←Matrix.det_reindex_self order8.symm,block_exact,
    Matrix.det_fromBlocks_zero₂₁,block_det]
  ring


end Ring

theorem quartic_X_factor {R : Type*} [CommRing R] [Nontrivial R] (h v : R[X])
    (hd : h.natDegree≤4) (vd : v.natDegree≤4) :
    h.resultant (X*v) 4 5=(h.coeff 0)*(h.resultant v 4 4) := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le vd
  have dx : (X*v).natDegree≤1+v.natDegree := natDegree_mul_le.trans (by simp)
  have hg := resultant_mul_right h (Polynomial.X : R[X]) v 4 hd
  simp only [natDegree_X] at hg
  have hx : h.resultant Polynomial.X 4 1=h.coeff 0 := by
    calc
      _ = h.resultant ((Polynomial.X : R[X])^(1:ℕ)) 4 1 := by rw [pow_one]
      _ = (-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ) := resultant_X_pow_right h 4 1 hd
      _ = _ := by ring
  rw [hx] at hg
  calc
    _ = (h.coeff 4)^l*h.resultant (X*v) 4 (1+v.natDegree) := by
      have num : (5:ℕ)=(1+v.natDegree)+l := by omega
      conv_lhs => arg 4; rw [num]
      exact resultant_add_right_deg _ _ _ _ _ dx
    _ = _ := by
      have pad : h.resultant v 4 4=(h.coeff 4)^l*h.resultant v 4 v.natDegree := by
        conv_lhs => arg 4; rw [e]
        exact resultant_add_right_deg _ _ _ _ l le_rfl
      rw [pad,hg]
      ring

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

omit [IsDomain R] in
private theorem shifted_quartic (a b c v : R) :
    taylor v (quartic a b c)=quartic a b (c+b*v^2+a*v^4) := by
  have f4 : (X+C v : R[X])^4=X^4+(C v)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  unfold quartic
  simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
  rw [f4,add_pow_char _ _ 2]
  simp only [←map_pow,map_mul]
  ring

omit [IsDomain R] [CharP R 2] in
private theorem quartic_degree_eq (a b c : R) (an : a≠0) : (quartic a b c).natDegree=4 := by
  apply le_antisymm (quartic_degree _ _ _)
  apply le_natDegree_of_ne_zero
  simpa [quartic,coeff_C_mul_X_pow,coeff_add,coeff_C] using an

/-- Padded resultant of the contact row after expressing its ordinate shift.
The coefficient relations permit any derivative operation with the stated product identities. -/
theorem contact_resultant (a b c A B D v w p q r M k : R)
    (an : a≠0)
    (pa : a*D+c*A=p^2) (qb : a*B+b*A=q^2) (rc : b*D+c*B=r^2)
    (keq : p^2+q*r=M^2*k) :
    let h := quartic a b c
    let g := quartic A B D
    let f := (X+C v)*g+C w*h
    h.resultant f 4 5=(c+b*v^2+a*v^4)*M^8*k^4 := by
  dsimp only
  let h := quartic a b c
  let g := quartic A B D
  let f := (X+C v)*g+C w*h
  change h.resultant f 4 5=_
  have hD : h.natDegree=4 := quartic_degree_eq _ _ _ an
  have fd : f.natDegree≤5 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C v).le (quartic_degree _ _ _))
    · exact natDegree_mul_le.trans (by rw [natDegree_C,hD]; decide)
  let d := c+b*v^2+a*v^4
  let E := D+B*v^2+A*v^4
  let h1 := quartic a b d
  let g1 := quartic A B E
  have f1 : taylor v f=X*g1+C w*h1 := by
    have dv : (C v+C v:R[X])=0 := CharTwo.add_self_eq_zero _
    unfold f
    simp only [map_add,taylor_mul,taylor_X,taylor_C,add_assoc,dv,add_zero, h,g,
      shifted_quartic,h1,g1,d,E]
  have clean : h1.resultant (X*g1+C w*h1) 4 5=h1.resultant (X*g1) 4 5 := by
    rw [mul_comm (C w) h1]
    exact resultant_add_mul_right h1 _ (C w) 4 5 (by rw [natDegree_C]; decide) (quartic_degree _ _ _)
  have transform : h.resultant f 4 5=h1.resultant (X*g1) 4 5 := by
    rw [←B6407RegularMissResultant.padded_taylor h f v hD fd,f1]
    change (taylor v (quartic a b c)).resultant _ _ _=_
    rw [shifted_quartic]
    exact clean
  rw [transform,quartic_X_factor _ _ (quartic_degree _ _ _) (quartic_degree _ _ _)]
  have zeroCoeff : h1.coeff 0=d := by simp [h1,quartic,coeff_C]
  rw [zeroCoeff,show h1.resultant g1 4 4=_ from even_quartic_resultant _ _ _ _ _ _]
  have p' : a*E+d*A=p^2+q^2*v^2 := by
    unfold E d
    linear_combination pa+v^2*qb+CharTwo.add_self_eq_zero (a*A*v^4)
  have r' : b*E+d*B=r^2+q^2*v^4 := by
    unfold E d
    linear_combination rc+v^4*qb+CharTwo.add_self_eq_zero (b*B*v^2)
  rw [p',r',qb]
  have e : (p^2+q^2*v^2)^2+q^2*(r^2+q^2*v^4)=(p^2+q*r)^2 := by
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    linear_combination CharTwo.add_self_eq_zero (q^4*v^4)
  rw [e,keq]
  ring

end Domain

section Field
variable {K : Type*} [Field K] [CharP K 2]



end Field


open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open B6407ExteriorNative B6407ExteriorHasse
local notation "K" => BinaryIRSProfile.Field





end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

end Merged_TerminalResultant6407

-- merged module TerminalNativeResultant6407
section Merged_TerminalNativeResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

noncomputable abbrev planeMap : K[X] →+* E := algebraMap K[X] E

noncomputable abbrev planeValue {D : KerD45Data} (S : KerD45Syzygy D) : E :=
  planeMap S.R/planeMap (S.p.comp (X^2))

noncomputable abbrev planeDerivative {D : KerD45Data} (S : KerD45Syzygy D) : E :=
  planeMap S.R.derivative/planeMap (S.p.comp (X^2))

private theorem quotient_coefficient {F : Type*} [Field F] (d r rp a ap p : F)
    (dn : d≠0) (line : ap*r+a*rp=d*p) :
    p=ap*(r/d)+a*(rp/d) := by
  field_simp
  linear_combination -line

theorem mapped_native_contact_forms {D : KerD45Data} (S : KerD45Syzygy D) :
    D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)) ∧
    D.f0.map planeMap=(X+C (planeValue S))*
        quartic (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative)
          (planeMap (D.gj 0).derivative)+C (planeDerivative S)*(D.f1.map planeMap) := by
  have form : D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)) := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [quartic]
    ring
  have δn : S.p.comp (X^2)≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have dn : planeMap (S.p.comp (X^2))≠0 := fun h =>
    δn ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
  have pj (j : Fin 3) : planeMap ((D.Pj j).comp (X^2))=
      planeMap (D.gj j).derivative*planeValue S+planeMap (D.gj j)*planeDerivative S := by
    have e := congrArg planeMap (syzygy_derivative S j)
    rw [derivative_mul,map_add,map_mul,map_mul,map_mul] at e
    exact quotient_coefficient _ _ _ _ _ _ dn e
  refine ⟨form,?_⟩
  rw [form,D.f0_eq_sum,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,pj,←gj_derivative,quartic,
    map_add,map_mul]
  norm_num
  ring

private theorem mapped_resultant_of_forms {F : Type*} [Field F] [CharP F 2]
    (h f : F[X]) (a b c a' b' c' v vd p q r M k : F)
    (hf : h=quartic a b c) (ff : f=(X+C v)*quartic a' b' c'+C vd*h)
    (an : a≠0) (pa : a*c'+c*a'=p^2) (qb : a*b'+b*a'=q^2) (rc : b*c'+c*b'=r^2)
    (keq : p^2+q*r=M^2*k) :
    resultant f h 5 4=(h.eval v)*M^8*k^4 := by
  rw [resultant_comm,show (5*4:ℕ)=20 by decide,show (-1:F)^20=1 by ring,one_mul,ff,hf]
  rw [contact_resultant a b c a' b' c' v vd p q r M k an pa qb rc keq]
  simp only [quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem mapped_native_resultant {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k : E)
    (pa : planeMap (D.gj 2*D.gj 0).derivative=p^2)
    (qb : planeMap (D.gj 2*D.gj 1).derivative=q^2)
    (rc : planeMap (D.gj 1*D.gj 0).derivative=r^2)
    (keq : p^2+q*r=M^2*k) :
    planeMap D.ResY=((D.f1.map planeMap).eval (planeValue S))*M^8*k^4 := by
  obtain ⟨h,f⟩ := mapped_native_contact_forms S
  have an : planeMap (D.gj 2)≠0 := fun z =>
    D.g2_ne_zero ((IsFractionRing.injective K[X] E) (z.trans (map_zero planeMap).symm))
  have ap (u v : K[X]) : planeMap (u*v).derivative=
      planeMap u*planeMap v.derivative+planeMap v*planeMap u.derivative := by
    rw [derivative_mul,map_add,map_mul,map_mul]
    ring
  rw [ap] at pa qb rc
  have e := mapped_resultant_of_forms (D.f1.map planeMap) (D.f0.map planeMap)
    (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
    (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative) (planeMap (D.gj 0).derivative)
    (planeValue S) (planeDerivative S) p q r M k h f an pa qb rc keq
  unfold KerD45Data.ResY
  rw [←resultant_map_map]
  exact e

theorem mapped_native_terminal_factorization {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k lam U T₁ : E)
    (pa : planeMap (D.gj 2*D.gj 0).derivative=p^2)
    (qb : planeMap (D.gj 2*D.gj 1).derivative=q^2)
    (rc : planeMap (D.gj 1*D.gj 0).derivative=r^2)
    (keq : p^2+q*r=M^2*k)
    (van : (D.f1.map planeMap).eval (planeValue S)=lam*planeMap (D.gj 2)*M^3*U*T₁^4) :
    planeMap D.ResY=lam*M^11*planeMap (D.gj 2)*U*(k*T₁)^4 := by
  rw [mapped_native_resultant S p q r M k pa qb rc keq,van]
  ring


end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

end Merged_TerminalNativeResultant6407

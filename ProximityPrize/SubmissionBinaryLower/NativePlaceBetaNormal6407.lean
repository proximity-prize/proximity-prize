import ProximityPrize.SubmissionBinaryLower.NativePlaceParity6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import Mathlib.FieldTheory.Separable
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

theorem ratio_square_of_flat_product (q O : E) (On : O≠0)
    (flat : rationalDerivative (q*O)=0) : ∃ L : E, L^2=q/O := by
  obtain ⟨Z,h⟩ := (rational_derivative_eq_zero_iff_square (q*O)).mp flat
  refine ⟨Z/O,?_⟩
  rw [div_pow,← h]
  field_simp

theorem common_fraction_representation (v : E) :
    ∃ d e : F[X], e≠0 ∧ IsCoprime d e ∧ v=ι d/ι e := by
  refine ⟨(ratModel v).num,(ratModel v).denom,(ratModel v).denom_ne_zero,
    (ratModel v).isCoprime_num_denom,?_⟩
  apply ratModel.injective
  rw [map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,RatFunc.num_div_denom]

/-- The beta flat ratio produces the reduced denominator and the squarefree
polynomial controlling its admissible site types. -/
theorem beta_denominator_normal_form (M : F[X]) (lam : F) (lam_ne : lam≠0)
    (q O f L : E) (On : O≠0) (qne : q≠0)
    (md : M.derivative=C lam)
    (od : rationalDerivative f=O^2)
    (qd : rationalDerivative (ι M*f)=q^2)
    (ratio : L^2=q/O) (flat : rationalDerivative L=0) :
    ∃ d e Mn : F[X], d≠0 ∧ e≠0 ∧ IsCoprime d e ∧ L=(ι d/ι e)^2 ∧
      Mn=M*e^8+d^8 ∧ Mn.derivative=C lam*e^8 ∧ Squarefree Mn ∧
      let f₁ := O/(ι e)^4
      q=f₁*(ι d)^4 ∧ ι (C lam)*f=f₁^2*ι Mn := by
  obtain ⟨root,eq⟩ := (rational_derivative_eq_zero_iff_square L).mp flat
  obtain ⟨d,e,en,cop,rootEq⟩ := common_fraction_representation root
  let Mn := M*e^8+d^8
  let f₁ := O/(ι e)^4
  have en' : ι e≠0 := fun h => en ((IsFractionRing.injective F[X] E) (by simpa using h))
  have le : L=(ι d/ι e)^2 := eq.trans (by rw [rootEq])
  have dn : d≠0 := by
    intro h
    have e := ratio
    rw [le,h,map_zero,zero_div,zero_pow (by decide : 2≠0),zero_pow (by decide : 2≠0)] at e
    exact div_ne_zero qne On e.symm
  have d1 : q=f₁*(ι d)^4 := by
    rw [le,← pow_mul] at ratio
    unfold f₁
    rw [div_pow] at ratio
    field_simp at ratio ⊢
    linear_combination -ratio
  have der8 (p : F[X]) : (p^8).derivative=0 := by
    rw [show (8:ℕ)=4*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^4)) (p^4)]
    exact CharTwo.add_self_eq_zero _
  have derivative_Mn : Mn.derivative=C lam*e^8 := by
    unfold Mn
    rw [derivative_add,derivative_mul,der8,der8,md,mul_zero,add_zero,add_zero]
  have cop' : IsCoprime Mn e := by
    obtain ⟨u,v,h⟩ : IsCoprime (d^8) e := cop.pow_left
    refine ⟨u,v-u*M*e^7,?_⟩
    unfold Mn
    linear_combination h
  have copC : IsCoprime Mn (C lam) := by
    refine ⟨0,C lam⁻¹,?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ lam_ne,map_one]
  have squarefree : Squarefree Mn := by
    apply Separable.squarefree
    rw [separable_def, derivative_Mn]
    exact copC.mul_right cop'.pow_right
  have qF : ι (C lam)*f+ι M*O^2=q^2 := by
    rw [← qd,rationalDerivative_mul,rationalDerivative_algebraMap,md,od]
  have src : ι (C lam)*f=f₁^2*ι Mn := by
    rw [d1,mul_pow] at qF
    have mulO : f₁*(ι e)^4=O := div_mul_cancel₀ _ (pow_ne_zero 4 en')
    have O2 : f₁^2*(ι e)^8=O^2 := by
      have h := congrArg (fun x : E => x^2) mulO
      simpa only [mul_pow,← pow_mul] using h
    simp only [Mn,map_add,map_mul,map_pow]
    rw [add_comm (ι M*(ι e)^8)]
    linear_combination qF + ι M*O2 - CharTwo.two_eq_zero (R := E)*ι M*f₁^2*(ι e)^8
  exact ⟨d,e,Mn,dn,en,cop,le,rfl,derivative_Mn,squarefree,d1,src⟩

/-- The beta root degree follows by comparing the two terms of `(M f)'` at
infinity. Only the actual dominance inequality is needed. -/
theorem beta_denominator_degree_links (M d e Mn : F[X]) (lam : F) (lam_ne : lam≠0)
    (q O f : E) (qn : q≠0) (on : O≠0) (fn : f≠0) (dn : d≠0) (en : e≠0) (mn : M≠0)
    (qId : q^2=ι (C lam)*f+ι M*O^2) (ratio : q/O=(ι d/ι e)^4)
    (Mdeg : M.natDegree=2097152) (Md : Mn.derivative=C lam*e^8)
    (dom : spatialDegree f < (M.natDegree : ℤ)+2*spatialDegree O) :
    d.natDegree=262144+e.natDegree ∧ 8*e.natDegree+1≤Mn.natDegree ∧
      spatialDegree q=1048576+spatialDegree O := by
  have nz (p : F[X]) (pn : p≠0) : ι p≠0 := fun z => pn
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  have lc := nz _ (C_ne_zero.mpr lam_ne)
  have dom' : spatialDegree (ι (C lam)*f) < spatialDegree (ι M*O^2) := by
    rw [spatialDegree_mul lc fn,spatialDegree_mul (nz _ mn) (pow_ne_zero 2 on),
      spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,spatialDegree_pow on]
    exact dom
  have qDeg := (spatialDegree_add_of_lt (mul_ne_zero lc fn) (mul_ne_zero (nz _ mn) (pow_ne_zero 2 on)) dom').2
  rw [← qId,spatialDegree_pow qn 2,spatialDegree_mul (nz _ mn) (pow_ne_zero 2 on),
    spatialDegree_algebraMap,spatialDegree_pow on 2,Mdeg] at qDeg
  have de := congrArg spatialDegree ratio
  rw [spatialDegree_div qn on,spatialDegree_pow (div_ne_zero (nz _ dn) (nz _ en)) 4,
    spatialDegree_div (nz _ dn) (nz _ en),spatialDegree_algebraMap,spatialDegree_algebraMap] at de
  have dMn : Mn.derivative≠0 := by rw [Md]; exact mul_ne_zero (C_ne_zero.mpr lam_ne) (pow_ne_zero 8 en)
  have mpos : 0<Mn.natDegree := Nat.pos_of_ne_zero (fun h => dMn (derivative_of_natDegree_zero h))
  have dv := natDegree_derivative_lt (ne_of_gt mpos)
  rw [Md,natDegree_mul (C_ne_zero.mpr lam_ne) (pow_ne_zero 8 en),natDegree_C,natDegree_pow,zero_add] at dv
  norm_num at qDeg de ⊢
  omega

/-- The derivative square root of a quotient uses the original denominator
and a polynomial numerator, regardless of cancellation in the quotient. -/
theorem quotient_derivative_square_root_polynomial (p M : F[X]) (Mn : M≠0)
    (g : E) (gn : g≠0) (der : rationalDerivative (ι p/ι M)=g^2) :
    ∃ b : F[X], b≠0 ∧ (p*M).derivative=b^2 ∧ g=ι b/ι M := by
  obtain ⟨a,b,form⟩ := polynomial_square_parity (p*M)
  have square_derivative (P : F[X]) : (P^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm (derivative P) P]
    exact CharTwo.add_self_eq_zero _
  have sd := congrArg derivative form
  rw [derivative_add,derivative_mul (f := (X : F[X])),derivative_X,square_derivative a,square_derivative b,
    mul_zero,one_mul,add_zero,zero_add] at sd
  have mn : ι M≠0 := fun e => Mn ((IsFractionRing.injective F[X] E) (by simpa using e))
  have sdMap : ι (p*M).derivative=(ι b)^2 := by rw [sd,map_pow]
  have e : g^2=(ι b/ι M)^2 := by
    rw [← der,rationalDerivative_div _ _ mn,rationalDerivative_algebraMap,rationalDerivative_algebraMap,
      div_pow,← sdMap,derivative_mul,map_add,map_mul,map_mul]
  have id : g=ι b/ι M := (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h => h.trans (CharTwo.neg_eq _))
  have bn : b≠0 := fun e => gn (by rw [id,e,map_zero,zero_div])
  exact ⟨b,bn,sd,id⟩

/-- Common numerator and locator roots survive in the numerator of a
derivative square root, giving a lower degree bound at infinity. -/
theorem degree_of_quotient_derivative_square_root (p M : F[X]) (Mn : M≠0)
    (g : E) (gn : g≠0) (der : rationalDerivative (ι p/ι M)=g^2)
    (s : Finset F) (hp : ∀ x∈s, p.eval x=0) (hm : ∀ x∈s, M.eval x=0) :
    (s.card : ℤ) ≤ (M.natDegree : ℤ)+spatialDegree g := by
  obtain ⟨b,bn,sd,id⟩ := quotient_derivative_square_root_polynomial p M Mn g gn der
  have mn : ι M≠0 := fun e => Mn ((IsFractionRing.injective F[X] E) (by simpa using e))
  have bn' : ι b≠0 := fun e => bn ((IsFractionRing.injective F[X] E) (by simpa using e))
  have root (x : F) (hx : x∈s) : 1≤b.rootMultiplicity x := by
    have ev := congrArg (eval x) sd
    rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,hp x hx,hm x hx,mul_zero,zero_mul,add_zero] at ev
    exact (rootMultiplicity_pos bn).mpr (sq_eq_zero_iff.mp ev.symm)
  have lo : s.card ≤ b.natDegree := by
    have e := Finset.sum_le_sum root
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at e
    exact e.trans (sum_multiplicities_le_degree b s)
  rw [id,spatialDegree_div bn' mn,spatialDegree_algebraMap,spatialDegree_algebraMap]
  omega

omit [CharP F 2] [PerfectRing F 2] in
/-- A root of the reduced beta numerator meets the squarefree source
polynomial exactly when it lies on the original locator. A root of the
denominator remains disjoint from the source. -/
theorem beta_source_root_classification (M d e Mn : F[X]) (lam : F) (ln : lam≠0)
    (cop : IsCoprime d e) (form : Mn=M*e^8+d^8) (der : Mn.derivative=C lam*e^8) (x : F) :
    (d.eval x=0 → e.eval x≠0 ∧ Mn.eval x=M.eval x*(e.eval x)^8 ∧
      (M.eval x=0 → Mn.rootMultiplicity x=1)) ∧
    (e.eval x=0 → Mn.eval x≠0) := by
  obtain ⟨u,v,h⟩ := cop
  have sep : ¬(d.eval x=0 ∧ e.eval x=0) := by
    rintro ⟨hd,he⟩
    have w := congrArg (eval x) h
    rw [eval_add,eval_mul,eval_mul,eval_one,hd,he,mul_zero,mul_zero,add_zero] at w
    exact zero_ne_one w
  constructor
  · intro hd
    have he : e.eval x≠0 := fun e => sep ⟨hd,e⟩
    have ev : Mn.eval x=M.eval x*(e.eval x)^8 := by
      rw [form,eval_add,eval_mul,eval_pow,eval_pow,hd,zero_pow (by decide : 8≠0),add_zero]
    refine ⟨he,ev,?_⟩
    intro hm
    have ed : Mn.derivative.eval x≠0 := by
      rw [der,eval_mul,eval_C,eval_pow]
      exact mul_ne_zero ln (pow_ne_zero 8 he)
    have dn : Mn.derivative≠0 := fun z => ed (by simp [z])
    have mp : Mn≠0 := fun z => dn (by rw [z,derivative_zero])
    have lo := (rootMultiplicity_pos mp).mpr (show Mn.eval x=0 by rw [ev,hm,zero_mul])
    have hi := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Mn x dn
    rw [rootMultiplicity_eq_zero ed] at hi
    omega
  · intro he
    have hd : d.eval x≠0 := fun d => sep ⟨d,he⟩
    rw [form,eval_add,eval_mul,eval_pow,eval_pow,he,zero_pow (by decide : 8≠0),mul_zero,zero_add]
    exact pow_ne_zero 8 hd


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

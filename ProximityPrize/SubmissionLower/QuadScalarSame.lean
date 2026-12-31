import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadScalarCubic
import Mathlib.Algebra.CharP.Algebra
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import ProximityPrize.SubmissionLower.QuadQuarticFinish
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
variable {k : Type} [Field k]
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
set_option maxHeartbeats 1150000
set_option maxRecDepth 10000
private theorem seed_map (σ : k →+* k) (p : Polynomial k) :
    MvPolynomial.map σ (Polynomial.eval₂ C (X 0 : Form k) p) =
      Polynomial.eval₂ C (X 0 : Form k) (p.map σ) := by
  have h : (MvPolynomial.map σ).comp (Polynomial.eval₂RingHom C (X 0 : Form k)) =
      (Polynomial.eval₂RingHom C (X 0 : Form k)).comp (Polynomial.mapRingHom σ) := by
    ext a <;> simp
  exact DFunLike.congr_fun h p

theorem part_map_coeff (σ : k →+* k) (H : Law) (i j : ℕ) :
    part (MvPolynomial.map (Polynomial.mapRingHom σ) H) i j =
      MvPolynomial.map σ (part H i j) := by
  have hi : Function.Injective (Polynomial.mapRingHom σ) :=
    Polynomial.map_injective σ σ.injective
  simp only [part,support_map_of_injective H hi,coeff_map,map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  split_ifs with hs
  · simp only [map_mul,map_pow,MvPolynomial.map_X]
    congr 1
    congr 1
    exact (seed_map σ (H.coeff e)).symm
  · rw [map_zero]

theorem part_scale (δ : k) (hδ : δ ≠ 0) (H : Law) (i j : ℕ) :
    part (C (Polynomial.C δ) * H) i j = C δ * part H i j := by
  have hs : (C (Polynomial.C δ) * H).support = H.support := by
    ext m
    simp [mem_support_iff,coeff_C_mul,hδ]
  simp only [part,hs,coeff_C_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  split_ifs with hh
  · change (Polynomial.eval₂RingHom C (X 0 : Form k)) (Polynomial.C δ * H.coeff e) *
        X 1 ^ e 0 * X 2 ^ e 1 = C δ *
          ((Polynomial.eval₂RingHom C (X 0 : Form k)) (H.coeff e) * X 1 ^ e 0 * X 2 ^ e 1)
    have hc : (Polynomial.eval₂RingHom C (X 0 : Form k)) (Polynomial.C δ) = C δ :=
      Polynomial.eval₂_C _ _
    rw [map_mul,hc]
    ac_rfl
  · rw [mul_zero]

theorem associated_parts {H : Law} (σ : k →+* k)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    ∃ δ : k, δ ≠ 0 ∧ ∀ i j, MvPolynomial.map σ (part H i j) = C δ * part H i j := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨q,hq,hq'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Units.isUnit u)
  obtain ⟨δ,hδ,hδ'⟩ := Polynomial.isUnit_iff.mp hq
  have hh : MvPolynomial.map (Polynomial.mapRingHom σ) H = C (Polynomial.C δ)*H := by
    rw [← hu,hq',← hδ',mul_comm]
  refine ⟨δ,hδ.ne_zero,fun i j => ?_⟩
  rw [← part_map_coeff,hh,part_scale δ hδ.ne_zero]

end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.ScalarRing
open MvPolynomial
variable {k : Type} [Field k]
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
abbrev Big (k : Type) [Field k] := MvPolynomial (Fin 5) k
abbrev Coeff (k : Type) [Field k] := MvPolynomial {i : Fin 5 // i ≠ 2} k
abbrev FieldCoeff (k : Type) [Field k] := FractionRing (Coeff k)

def slot (s : Fin 2) : Fin 4 → Fin 5 := ![0,1,2,⟨3+s.val,by omega⟩]

theorem slot_inj (s : Fin 2) : Function.Injective (slot s) := by
  fin_cases s <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

abbrev lift (s : Fin 2) (A : MvPolynomial (Fin 4) k) : Big k := rename (slot s) A

def poly : Big k →+* Polynomial (FieldCoeff k) :=
  (Polynomial.mapRingHom (algebraMap (Coeff k) (FieldCoeff k))).comp
    ((optionEquivLeft k {i : Fin 5 // i ≠ 2}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe (2:Fin 5)).symm).toRingHom)

theorem poly_injective : Function.Injective (poly (k:=k)) :=
  (Polynomial.map_injective _ (IsFractionRing.injective (Coeff k) (FieldCoeff k))).comp
    ((optionEquivLeft k {i : Fin 5 // i ≠ 2}).injective.comp
      (rename_injective _ (Equiv.optionSubtypeNe (2:Fin 5)).symm.injective))

theorem poly_degree (A : Big k) : (poly A).natDegree = degreeOf 2 A := by
  change (((optionEquivLeft k {i : Fin 5 // i ≠ 2})
    (rename (Equiv.optionSubtypeNe (2 : Fin 5)).symm A)).map
    (algebraMap (Coeff k) (FieldCoeff k))).natDegree = degreeOf 2 A
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Coeff k) (FieldCoeff k))]
  exact (degreeOf_eq_natDegree 2 A).symm

@[simp] theorem poly_const (c : k) : poly (C c : Big k) =
    Polynomial.C (algebraMap (Coeff k) (FieldCoeff k) (C c)) := by
  simp [poly]

@[simp] theorem poly_vel : poly (X (2:Fin 5) : Big k) = Polynomial.X := by
  simp [poly,Equiv.optionSubtypeNe_symm_apply]

theorem poly_coord {i : Fin 5} (hi : i ≠ 2) : poly (X i : Big k) =
    Polynomial.C (algebraMap (Coeff k) (FieldCoeff k) (X ⟨i,hi⟩)) := by
  simp [poly,Equiv.optionSubtypeNe_symm_apply,hi]

theorem poly_degree_lift (s : Fin 2) (A : MvPolynomial (Fin 4) k) :
    (poly (lift s A)).natDegree = degreeOf 2 A := by
  rw [poly_degree]
  exact degreeOf_rename_of_injective (slot_inj s) 2

theorem poly_diff (A : Big k) :
    poly (pderiv 2 A) = (poly A).derivative := by
  induction A using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ,Polynomial.derivative_add]
  | mul_X P i hP =>
    have hx : poly (pderiv 2 (X i : Big k)) = (poly (X i : Big k)).derivative := by
      by_cases h : i=2
      · subst i; simp
      · rw [pderiv_X_of_ne h,map_zero,poly_coord h,Polynomial.derivative_C]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul,Polynomial.derivative_mul,hP,hx]

theorem lift_diff (s : Fin 2) (i : Fin 4) (A : MvPolynomial (Fin 4) k) :
    pderiv (slot s i) (lift s A) = lift s (pderiv i A) :=
  pderiv_rename (slot_inj s) i A

theorem poly_diff_lift (s : Fin 2) (A : MvPolynomial (Fin 4) k) :
    poly (lift s (pderiv 2 A)) = (poly (lift s A)).derivative := by
  have h : pderiv 2 (lift s A) = lift s (pderiv 2 A) := lift_diff s 2 A
  rw [←h,poly_diff]

def drift (A : Big k) : Big k :=
  pderiv 0 A + X 2 * pderiv 1 A

theorem drift_mul (A B : Big k) :
    drift (A*B) = drift A * B + A * drift B := by
  simp only [drift,pderiv_mul]
  ring

theorem drift_sub (A B : Big k) :
    drift (A-B) = drift A - drift B := by
  simp [drift,map_sub,mul_sub]
  ring

theorem drift_lift (s : Fin 2) (A : MvPolynomial (Fin 4) k) :
    drift (lift s A) = lift s (pderiv 0 A+X 2*pderiv 1 A) := by
  unfold drift
  have h₀ : pderiv 0 (lift s A) = lift s (pderiv 0 A) := lift_diff s 0 A
  have h₁ : pderiv 1 (lift s A) = lift s (pderiv 1 A) := lift_diff s 1 A
  rw [h₀,h₁]
  change _ = (rename (slot s)) (pderiv 0 A+X 2*pderiv 1 A)
  rw [map_add,map_mul,rename_X]
  rfl

private theorem partial_width (i j : Fin 5) (A : Big k) :
    degreeOf i (pderiv j A) ≤ degreeOf i A := by
  apply degreeOf_le_iff.mpr
  intro e he
  have hr := left_ne_zero_of_mul (show
      A.coeff (e+Finsupp.single j 1) * (↑(e j)+1) ≠ 0 by
    rw [←coeff_pderiv]
    exact mem_support_iff.mp he)
  have he' := le_degreeOf_of_mem_support i (mem_support_iff.mpr hr)
  rw [Finsupp.add_apply] at he'
  omega

theorem drift_width (A : Big k) : degreeOf 2 (drift A) ≤ degreeOf 2 A+1 := by
  refine (degreeOf_add_le ..).trans (max_le
    ((partial_width ..).trans (Nat.le_succ _)) ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_self]
  have := partial_width 2 1 A
  omega

theorem lift_injective (s : Fin 2) :
    Function.Injective (lift s : MvPolynomial (Fin 4) k → Big k) :=
  rename_injective _ (slot_inj s)

theorem lift_same (A : MvPolynomial (Fin 4) k) (h : degreeOf 3 A = 0) :
    lift 0 A = lift 1 A := by
  change (rename (slot 0)).toRingHom A = (rename (slot 1)).toRingHom A
  refine MvPolynomial.hom_congr_vars (by ext c; simp) (fun i hi _ => ?_) rfl
  change (rename (slot 0)) (X i : MvPolynomial (Fin 4) k) = (rename (slot 1)) (X i)
  rw [rename_X,rename_X]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (mem_vars_iff_degreeOf_ne_zero.mp hi h).elim

theorem image_const (A : Big k) (h : degreeOf 2 A = 0) :
    poly A = Polynomial.C (poly A).constantCoeff :=
  (Polynomial.eq_C_of_natDegree_eq_zero ((poly_degree A).trans h))

def velocity (P Q : Big k) : Polynomial (FieldCoeff k) :=
  Polynomial.C (((poly Q).constantCoeff)⁻¹) * poly P

def sideRatio (P Q : Big k) : Polynomial (FieldCoeff k) :=
  Polynomial.C (((poly Q).constantCoeff ^ 2)⁻¹) * poly (Q * drift P - P * drift Q)

theorem velocity_clear (P Q : Big k) (hq : Q ≠ 0) (hd : degreeOf 2 Q = 0) :
    poly P = poly Q * velocity P Q := by
  have hn : (poly Q).constantCoeff ≠ 0 := by
    rw [← Polynomial.C_ne_zero, ← image_const Q hd]
    exact fun he => hq (poly_injective (he.trans (map_zero poly).symm))
  rw [velocity, ← mul_assoc]
  nth_rw 1 [image_const Q hd]
  rw [← Polynomial.C_mul,mul_inv_cancel₀ hn,map_one,one_mul]

theorem sideRatio_clear (P Q : Big k) (hq : Q ≠ 0) (hd : degreeOf 2 Q = 0) :
    poly (Q * drift P - P * drift Q) = poly Q ^ 2 * sideRatio P Q := by
  have hn : (poly Q).constantCoeff ≠ 0 := by
    rw [← Polynomial.C_ne_zero, ← image_const Q hd]
    exact fun he => hq (poly_injective (he.trans (map_zero poly).symm))
  rw [sideRatio, ← mul_assoc]
  nth_rw 1 [image_const Q hd]
  rw [← map_pow, ← Polynomial.C_mul,mul_inv_cancel₀ (pow_ne_zero _ hn),map_one,one_mul]

theorem velocity_degree (P Q : Big k) (hq : Q ≠ 0) (hd : degreeOf 2 Q = 0) :
    (velocity P Q).natDegree = degreeOf 2 P := by
  have hn : (poly Q).constantCoeff ≠ 0 := by
    rw [← Polynomial.C_ne_zero, ← image_const Q hd]
    exact fun he => hq (poly_injective (he.trans (map_zero poly).symm))
  rw [velocity, Polynomial.natDegree_C_mul (inv_ne_zero hn),poly_degree]

private theorem side_num_width (P Q : Big k) (hd : degreeOf 2 Q = 0) :
    degreeOf 2 (Q * drift P - P * drift Q) ≤ degreeOf 2 P+1 := by
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
  · rw [hd, zero_add]; exact drift_width P
  · exact Nat.add_le_add_left ((drift_width Q).trans_eq (by rw [hd])) _

theorem sideRatio_degree (P Q : Big k) (hd : degreeOf 2 Q = 0) :
    (sideRatio P Q).natDegree ≤ degreeOf 2 P+1 := by
  unfold sideRatio
  exact (Polynomial.natDegree_C_mul_le ..).trans ((poly_degree _).le.trans (side_num_width P Q hd))

theorem cross_identity (P Q R S : Big k) (hq : Q ≠ 0) (hs : S ≠ 0)
    (hdq : degreeOf 2 Q = 0) (hds : degreeOf 2 S = 0) :
    poly (P*S-R*Q) = poly (Q*S) * (velocity P Q-velocity R S) := by
  rw [map_sub,map_mul,map_mul,map_mul,velocity_clear P Q hq hdq,velocity_clear R S hs hds]
  ring

theorem cross_degree (P Q R S : Big k) (hq : Q ≠ 0) (hs : S ≠ 0)
    (hdq : degreeOf 2 Q = 0) (hds : degreeOf 2 S = 0) :
    degreeOf 2 (P*S-R*Q) = (velocity P Q-velocity R S).natDegree := by
  have hdsq : degreeOf 2 (Q*S) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by simp [hdq,hds]))
  have hn : (poly (Q*S)).constantCoeff ≠ 0 := by
    rw [← Polynomial.C_ne_zero, ← image_const (Q*S) hdsq]
    exact fun he => mul_ne_zero hq hs (poly_injective (he.trans (map_zero poly).symm))
  rw [← poly_degree,cross_identity P Q R S hq hs hdq hds,image_const (Q*S) hdsq,
    Polynomial.natDegree_C_mul hn]

theorem sideRatio_difference (P Q R S : Big k) (hq : Q ≠ 0) (hs : S ≠ 0)
    (hdq : degreeOf 2 Q = 0) (hds : degreeOf 2 S = 0) :
    (sideRatio P Q-sideRatio R S).natDegree ≤ (velocity P Q-velocity R S).natDegree+1 := by
  have hdsq : degreeOf 2 (Q*S) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by simp [hdq,hds]))
  have hn : (poly (Q*S)).constantCoeff ≠ 0 := by
    rw [← Polynomial.C_ne_zero, ← image_const (Q*S) hdsq]
    exact fun he => mul_ne_zero hq hs (poly_injective (he.trans (map_zero poly).symm))
  have hC :
      (Q*S)*drift (P*S-R*Q)-(P*S-R*Q)*drift (Q*S) =
        S^2*(Q*drift P-P*drift Q)-Q^2*(S*drift R-R*drift S) := by
    simp only [drift_mul,drift_sub]
    ring
  have hC' : poly ((Q*S)*drift (P*S-R*Q)-(P*S-R*Q)*drift (Q*S)) =
      poly (Q*S)^2*(sideRatio P Q-sideRatio R S) := by
    rw [hC,map_sub,map_mul,map_mul,map_pow,map_pow,sideRatio_clear P Q hq hdq,
      sideRatio_clear R S hs hds,map_mul]
    ring
  have hdeg := side_num_width (P*S-R*Q) (Q*S) hdsq
  rw [← poly_degree,hC',image_const (Q*S) hdsq,← map_pow,Polynomial.natDegree_C_mul (pow_ne_zero _ hn),
    cross_degree P Q R S hq hs hdq hds] at hdeg
  exact hdeg

end Aster71.Plane.QuadTaylor.Singular.ScalarRing
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Singular Singular.ScalarRing
variable {k : Type} [Field k]
  {P Q R S : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
private def chartω (s : Fin 2) : Form k →+* Polynomial (FieldCoeff k) :=
  poly.comp (rename (slot s)).toRingHom

private theorem chart_part (H : MvPolynomial (Fin 4) (Polynomial k)) (i j : ℕ) :
    chartω 0 (part H i j) = chartω 1 (part H i j) :=
  congrArg poly (lift_same _ (part_free H i j))

private theorem chart_lift_degree (s : Fin 2) (A : Form k) :
    degreeOf 2 (lift s A) = degreeOf 2 A :=
  degreeOf_rename_of_injective (slot_inj s) 2

private theorem chart_law (s : Fin 2) (h : FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H≤7) (hU : part H 2 1=0)
    (hQ : Q≠0) (hqd : degreeOf 2 Q=0) :
    let V := velocity (lift s P) (lift s Q)
    let T := sideRatio (lift s P) (lift s Q)
    scalarQuadLaw (chartω s (part H 0 2)) (chartω s (part H 1 1))
      (chartω s (part H 0 1)) (chartω s (part H 3 0)) (chartω s (part H 2 0))
      (chartω s (part H 1 0)) (chartω s (part H 0 0)) V (scalarAcceleration V T) = 0 := by
  dsimp only
  let V := velocity (lift s P) (lift s Q)
  let T := sideRatio (lift s P) (lift s Q)
  let ω := chartω (k:=k) s
  have hQ' : lift s Q ≠ 0 := fun e => hQ ((lift_injective s) (e.trans (map_zero _).symm))
  have hqd' := (chart_lift_degree s Q).trans hqd
  have hω : Function.Injective ω := poly_injective.comp (lift_injective s)
  have hωQ : ω Q ≠ 0 := fun e => hQ (hω (e.trans (map_zero _).symm))
  have hV : ω P=ω Q*V := velocity_clear _ _ hQ' hqd'
  have hT : ω (Q*Rank.side P-P*Rank.side Q)=ω Q^2*T := by
    have hh := sideRatio_clear (lift s P) (lift s Q) hQ' hqd'
    rw [drift_lift,drift_lift] at hh
    change poly ((rename (slot s)) Q * (rename (slot s)) (Rank.side P) -
      (rename (slot s)) P * (rename (slot s)) (Rank.side Q)) = _ at hh
    rw [← map_mul,←map_mul,← map_sub] at hh
    exact hh
  have hD : (ω Q).derivative = 0 := by
    change (poly (lift s Q)).derivative = 0
    rw [image_const _ hqd',Polynomial.derivative_C]
  have hDP : ω (pderiv 2 P)=ω Q*V.derivative := by
    have hh : ω (pderiv 2 P)=(ω P).derivative := poly_diff_lift s P
    rw [hh,hV,Polynomial.derivative_mul,hD,zero_mul,zero_add]
  have hDQ : pderiv 2 Q=0 :=
    pderiv_eq_zero_of_notMem_vars fun hn => mem_vars_iff_degreeOf_ne_zero.mp hn hqd
  have hJ : ω (Ray.chartJetFull P Q) = ω Q^3*scalarAcceleration V T := by
    have hj : ω (Ray.chartJetFull P Q)=
        ω Q*ω (Q*Rank.side P-P*Rank.side Q)+ω P*ω Q*ω (pderiv 2 P) := by
      simp only [Ray.chartJetFull,Ray.chartJet,hDQ,mul_zero,sub_zero,map_sub,map_mul,map_add,map_pow]
      ring
    rw [hj,hT,hV,hDP]
    unfold scalarAcceleration
    ring
  have hh := h.specialize hw ω V (scalarAcceleration V T) hωQ hV hJ
  rw [expand hw,hU,map_zero,zero_mul,zero_add] at hh
  unfold scalarQuadLaw
  dsimp only [ω] at hh
  simpa only [add_assoc] using hh

private theorem chart_part_width (s : Fin 2) (hw : weightedTotalDegree Fin.val H≤7)
    {i j n : ℕ} (ha : 7 ≤ n+2*i+3*j) :
    (chartω s (part H i j)).natDegree ≤ n := by
  change (poly (lift s (part H i j))).natDegree ≤ n
  rw [poly_degree_lift]
  by_cases hp : part H i j=0
  · simp [hp]
  · have := part_degree hw hp
    omega

theorem cubic_label_width [CharP k 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hU : part H 2 1=0) (hQ : Q≠0) (hqd : degreeOf 2 Q=0)
    (hd : 3≤degreeOf 2 P) (hp : degreeOf 2 P<2130706433) :
    degreeOf 2 P=3 ∧ degreeOf 2 (part H 0 2)=0 := by
  let P' := lift 0 P
  let Q' := lift 0 Q
  have hQ' : Q'≠0 := fun e => hQ ((lift_injective 0) (e.trans (map_zero _).symm))
  have hqd' : degreeOf 2 Q'=0 := (chart_lift_degree 0 Q).trans hqd
  have hF : Function.Injective (chartω (k:=k) 0) := poly_injective.comp (lift_injective 0)
  have hE : chartω 0 (part H 0 2) ≠ 0 := fun e => part_ne hw hH (hF (e.trans (map_zero _).symm))
  have hv := (velocity_degree P' Q' hQ' hqd').trans (chart_lift_degree 0 P)
  have ht : (sideRatio P' Q').natDegree≤(velocity P' Q').natDegree+1 := by
    rw [velocity_degree _ _ hQ' hqd']
    exact sideRatio_degree _ _ hqd'
  have hh := scalar_cubic_degree hE (chart_part_width 0 hw (by decide : 7≤2+2*1+3*1))
    (chart_part_width 0 hw (by decide : 7≤4+2*0+3*1))
    (chart_part_width 0 hw (by decide : 7≤1+2*3+3*0))
    (chart_part_width 0 hw (by decide : 7≤3+2*2+3*0))
    (chart_part_width 0 hw (by decide : 7≤5+2*1+3*0))
    (chart_part_width 0 hw (by decide : 7≤7+2*0+3*0))
    (hd.trans_eq hv.symm) (hv.trans_lt hp) ht (chart_law 0 h hw hU hQ hqd)
  exact ⟨hv.symm.trans hh.1,(poly_degree_lift 0 _).symm.trans hh.2⟩

/-- If the remaining cubic coefficient is velocity-free, two cubic flows
for the same law have cross-difference free of the velocity. -/
theorem cubic_cross_free [CharP k 2130706433]
    (h : FormalFlow P Q H) (h' : FormalFlow R S H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hU : part H 2 1=0) (hC : degreeOf 2 (part H 3 0)=0)
    (hQ : Q≠0) (hS : S≠0) (hqd : degreeOf 2 Q=0) (hsd : degreeOf 2 S=0)
    (hd : degreeOf 2 P=3) (hd' : degreeOf 2 R=3) :
    degreeOf 2 (lift 0 P*lift 1 S-lift 1 R*lift 0 Q)=0 := by
  let P' := lift 0 P
  let Q' := lift 0 Q
  let R' := lift 1 R
  let S' := lift 1 S
  have hQ' : Q'≠0 := fun e => hQ ((lift_injective 0) (e.trans (map_zero _).symm))
  have hS' : S'≠0 := fun e => hS ((lift_injective 1) (e.trans (map_zero _).symm))
  have hqd' : degreeOf 2 Q'=0 := (chart_lift_degree 0 Q).trans hqd
  have hsd' : degreeOf 2 S'=0 := (chart_lift_degree 1 S).trans hsd
  have hV := (velocity_degree P' Q' hQ' hqd').trans ((chart_lift_degree 0 P).trans hd)
  have hV' := (velocity_degree R' S' hS' hsd').trans ((chart_lift_degree 1 R).trans hd')
  have ht : (sideRatio P' Q').natDegree≤4 :=
    (sideRatio_degree _ _ hqd').trans (by rw [show degreeOf 2 P'=3 from (chart_lift_degree 0 P).trans hd])
  have ht' : (sideRatio R' S').natDegree≤4 :=
    (sideRatio_degree _ _ hsd').trans (by rw [show degreeOf 2 R'=3 from (chart_lift_degree 1 R).trans hd'])
  have hF : Function.Injective (chartω (k:=k) 0) := poly_injective.comp (lift_injective 0)
  have hE : chartω 0 (part H 0 2) ≠ 0 := fun e => part_ne hw hH (hF (e.trans (map_zero _).symm))
  have he₀ := (cubic_label_width h hw hH hU hQ hqd (by omega) (by omega)).2
  have he : chartω 0 (part H 0 2)=Polynomial.C ((chartω 0 (part H 0 2)).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero ((poly_degree_lift 0 _).trans he₀)
  have he' : (chartω 0 (part H 0 2)).coeff 0 ≠ 0 := by
    intro e
    exact hE (he.trans (by rw [e, map_zero]))
  have hC' : (chartω 0 (part H 3 0)).natDegree = 0 := (poly_degree_lift 0 _).trans hC
  have h1 := chart_law 0 h hw hU hQ hqd
  have h2 := chart_law 1 h' hw hU hS hsd
  simp only [← chart_part H] at h2
  rw [he] at h1 h2
  exact (cross_degree P' Q' R' S' hQ' hS' hqd' hsd').trans <|
    scalar_cubic_difference he'
      (chart_part_width 0 hw (by decide : 7≤2+2*1+3*1))
      (chart_part_width 0 hw (by decide : 7≤4+2*0+3*1)) hC'
      (chart_part_width 0 hw (by decide : 7≤3+2*2+3*0))
      (chart_part_width 0 hw (by decide : 7≤5+2*1+3*0))
      (chart_part_width 0 hw (by decide : 7≤7+2*0+3*0)) hV hV' ht ht'
      (sideRatio_difference P' Q' R' S' hQ' hS' hqd' hsd') h1 h2

end Aster71.Plane.QuadTaylor.FormalFlow
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Singular Singular.ScalarRing

variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q R S : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}

/-- A velocity-free cross-difference vanishes on the whole velocity line if
both descriptions agree at the actual derivative of the given path. -/
theorem cross_line_of_velocity_free (y : Polynomial k) (z z' : k)
    (h : degreeOf 2 (lift 0 P*lift 1 S-lift 1 R*lift 0 Q)=0)
    (h₀ : sample z y P * sample z' y S=sample z' y R * sample z y Q) :
    ∀ v : Polynomial k,
      let ev := fun c => eval₂Hom Polynomial.C ![Polynomial.X,y,v,Polynomial.C c]
      ev z P * ev z' S=ev z' R * ev z Q := by
  let F := lift 0 P*lift 1 S-lift 1 R*lift 0 Q
  let ψ := fun v : Polynomial k => eval₂Hom Polynomial.C
    ![Polynomial.X,y,v,Polynomial.C z,Polynomial.C z']
  let ev := fun (v : Polynomial k) (c : k) => eval₂Hom Polynomial.C ![Polynomial.X,y,v,Polynomial.C c]
  have h0 (v : Polynomial k) (L : Form k) : ψ v (lift 0 L)=ev v z L := by
    unfold ψ ev
    rw [eval₂Hom_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  have h1 (v : Polynomial k) (L : Form k) : ψ v (lift 1 L)=ev v z' L := by
    unfold ψ ev
    rw [eval₂Hom_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hconst (v : Polynomial k) : ψ v F = ψ y.derivative F := by
    unfold ψ
    refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    fin_cases i
    · rfl
    · rfl
    · exact (mem_vars_iff_degreeOf_ne_zero.mp hi h).elim
    · rfl
    · rfl
  have hf (v : Polynomial k) : ψ v F=ev v z P*ev v z' S-ev v z' R*ev v z Q := by
    simp only [F,map_sub,map_mul,h0,h1]
  intro v
  apply sub_eq_zero.mp
  change ev v z P*ev v z' S-ev v z' R*ev v z Q=0
  rw [←hf,hconst,hf]
  exact sub_eq_zero.mpr h₀

theorem cubic_same (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hw : weightedTotalDegree Fin.val H≤7) (hH : degreeOf 3 H=2)
    (hU : part H 2 1=0) (hC : degreeOf 2 (part H 3 0)=0)
    (hd : degreeOf 2 P=3) (hd' : degreeOf 2 R=3)
    (hqd : degreeOf 2 Q=0) (hsd : degreeOf 2 S=0)
    (hy : ∀ A∈({P,Q,R,S} : Set (Form k)), degreeOf 1 A≤85)
    (g : Polynomial k) (z z' : k)
    (he : sample z g Q * g.derivative.derivative = sample z g P)
    (he' : sample z' g S * g.derivative.derivative = sample z' g R)
    (hq : sample z g Q≠0) (hs : sample z' g S≠0)
    (hn : eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0) :
    Label.Same P Q R S z z' := by
  have hQ : Q≠0 := fun e => hq (by simp [e])
  have hS : S≠0 := fun e => hs (by simp [e])
  have hf := cubic_cross_free h h' hw hH hU hC hQ hS hqd hsd hd hd'
  have heq : sample z g P * sample z' g S=sample z' g R * sample z g Q := by
    rw [←he,←he']
    ring
  exact line_identity h h' hw hy g z z' he hq hs hn (cross_line_of_velocity_free g z z' hf heq)

end Aster71.Plane.QuadTaylor.FormalFlow

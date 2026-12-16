import ProximityPrize.SubmissionBinaryLower.OrderOneProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders B6407Prefix
open B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem order_three_fibre {D : KerD45Data} (i : I) (three : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    D.f1.map (evalRingHom x)=0 ∧
    taylor y (D.f0.map (evalRingHom x))=monomial 5 ((D.gj 2).derivative.eval x) ∧
    (D.gj 2).derivative.eval x≠0 ∧ (D.gj 2).rootMultiplicity x=1 := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let sf := shiftBi x y D.f0
  let sh := shiftBi x y D.f1
  have raw := D.local_biMult_f0_f1 i
  have h0 (j : ℕ) (lo : j<5) : (sh.coeff j).coeff 0=0 :=
    raw.2 0 j (by rw [three]; simpa using lo)
  have f0 (j : ℕ) (lo : j<5) : (sf.coeff j).coeff 0=0 :=
    raw.1 0 j (by rw [three]; simpa using lo)
  have hc : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fc : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext_iff.mpr
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases ht : j<5
    · rw [←coeff_zero_eq_eval_zero,h0 _ ht]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have zr : D.f1.map (evalRingHom x)=0 := by
    change residue (shiftBi x y D.f1)=0 at zero
    rw [shifted_fibre] at zero
    exact (taylorEquiv y).injective (by simpa using zero)
  have top : (residue sf).coeff 5=(D.gj 2).derivative.eval x := by
    change (residue (shiftBi x y D.f0)).coeff 5=_
    rw [residue,coeff_map,D.shiftBi_f0_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num [gj_derivative,KerD45Data.Bsh,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  have e : residue sf=monomial 5 ((D.gj 2).derivative.eval x) := by
    apply Polynomial.ext_iff.mpr
    intro j
    by_cases h : j=5
    · simpa [h] using top
    · rw [coeff_monomial,Finsupp.single_eq_of_ne h]
      change (residue sf).coeff j=0
      rw [residue,coeff_map]
      change (sf.coeff j).eval 0=0
      by_cases ht : j<5
      · rw [←coeff_zero_eq_eval_zero,f0 _ ht]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have dn : (D.gj 2).derivative.eval x≠0 := by
    intro z
    rw [z,monomial_zero_right] at e
    change residue (shiftBi x y D.f0)=0 at e
    rw [shifted_fibre] at e
    have ff := (taylorEquiv y).injective (by simpa using e)
    exact ((primitive.resolve_right (fun nz => nz zr)) ff)
  have az : (D.gj 2).eval x=0 := by
    have z := congrArg (fun p : K[X] => p.coeff 4) zr
    rw [coeff_map,coeff_zero,D.f1_eq_sum,Fin.sum_univ_three] at z
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at z
    norm_num at z
    exact z
  have dd : (D.gj 2).derivative≠0 := fun z => dn (by simp [z])
  have dl := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2) x dd
  rw [rootMultiplicity_eq_zero dn] at dl
  have pos := (rootMultiplicity_pos D.g2_ne_zero).mpr az
  change 0<(D.gj 2).rootMultiplicity x at pos
  change residue (shiftBi x y D.f0)=_ at e
  rw [shifted_fibre] at e
  refine ⟨zr,e,dn,?_⟩
  change (D.gj 2).rootMultiplicity x=1
  omega

private theorem spatial_shift_coeff {F : Type*} [Field F] (f : BiPoly F) (x y : F) (j : ℕ) :
    ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j := by
  let j₀ := compRingHom (C x+X)
  have inside : (X+C (C y) : BiPoly F).map j₀=C (C y)+X := by
    rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
    change X+C ((C y).comp (C x+X))=C (C y)+X
    rw [C_comp,add_comm]
  have e : (taylor (C y) f).map j₀=shiftBi x y f := by
    rw [taylor_apply,Polynomial.map_comp,inside]
    rfl
  have h := congrArg (fun p : BiPoly F => p.coeff j) e
  rw [coeff_map] at h
  exact h

private theorem horizontal_shift_odd_zero (D : KerD45Data) (x y : K) (j n : ℕ) :
    ((shiftBi x y D.f0).coeff j).coeff (2*n+1)=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split_ifs <;> simp only [coeff_add,coeff_zero,zero_add,add_zero] <;>
    first | exact comp_X_sq_coeff_odd _ n | rw [comp_X_sq_coeff_odd,comp_X_sq_coeff_odd,add_zero]

private theorem order_three_even_ordinate_coefficient {D : KerD45Data}
    (i : I) (three : D.k i=3) (j : ℕ) (j₀ : j=0 ∨ j=2 ∨ j=4) :
    (X-C (BinaryIRSProfile.domain i))^(6-j)∣(taylor (C (D.y i)) D.f0).coeff j := by
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  by_cases lo : n+j<5
  · exact (D.local_biMult_f0_f1 i).1 n j (by rw [three]; exact lo)
  · have e : n=2*(n/2)+1 := by omega
    rw [e]
    exact horizontal_shift_odd_zero D _ _ j (n/2)

theorem native_even_ordinate_contact {D : KerD45Data} (i : I) (j : ℕ)
    (hj : j=0 ∨ j=2 ∨ j=4) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j) ∣ (taylor (C (D.y i)) D.f0).coeff j := by
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  by_cases lo : n+j<2*D.k i-1
  · exact (D.local_biMult_f0_f1 i).1 n j lo
  · have e : n=2*(n/2)+1 := by rcases hj with rfl|rfl|rfl <;> omega
    rw [e]
    exact horizontal_shift_odd_zero D _ _ j (n/2)

private theorem taylor_coeff_congr_dvd {R : Type*} [CommRing R] (P : R[X])
    (liftY y z : R) (j : ℕ) (divides : z ∣ liftY-y) (h : z ∣ (taylor y P).coeff j) :
    z ∣ (taylor liftY P).coeff j := by
  rw [taylor_coeff] at h ⊢
  let H := hasseDeriv j P
  change z ∣ H.eval y at h
  have d := _root_.map_dvd (evalRingHom liftY) (X_sub_C_dvd_sub_C_eval (p := H) (a := y))
  have e : liftY-y ∣ H.eval liftY-H.eval y := by
    simpa only [map_sub, coe_evalRingHom, eval_X, eval_C] using d
  have e' := dvd_add (divides.trans e) h
  simpa only [sub_add_cancel] using e'

/-- Any ordinate lift congruent to the received ordinate through order eight
preserves the even Taylor contacts of the native free row. -/
theorem native_even_ordinate_contact_flat_lift {D : KerD45Data} (i : I) (j : ℕ)
    (hj : j=0 ∨ j=2 ∨ j=4) (small : D.k i≤4) (liftY : K[X])
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j) ∣ (taylor liftY D.f0).coeff j := by
  exact taylor_coeff_congr_dvd D.f0 liftY (C (D.y i)) _ j
    ((pow_dvd_pow _ (by omega)).trans lift) (native_even_ordinate_contact i j hj)

theorem order_three_horizontal_orders {D : KerD45Data} (i : I) (three : D.k i=3) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    (X-C x)^5∣D.f1.eval (C y) ∧
    (X-C x)^6∣D.f0.eval (C y) ∧
    (X-C x)^4∣(taylor (C y) D.f0).coeff 2 ∧
    (X-C x)^2∣(taylor (C y) D.f0).coeff 4 := by
  dsimp only
  have eq (f : BiPoly K) : (taylor (C (D.y i)) f).coeff 0=f.eval (C (D.y i)) := by
    rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←eq]
    apply pow_dvd_of_shift_coeff_zero
    intro n hn
    rw [spatial_shift_coeff]
    exact (D.local_biMult_f0_f1 i).2 n 0 (by rw [three]; simpa using hn)
  · rw [←eq]
    exact order_three_even_ordinate_coefficient i three 0 (Or.inl rfl)
  · exact order_three_even_ordinate_coefficient i three 2 (Or.inr (Or.inl rfl))
  · exact order_three_even_ordinate_coefficient i three 4 (Or.inr (Or.inr rfl))

theorem native_middle_contact {D : KerD45Data} (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-3) ∣ D.gj 1 := by
  let y := D.y i
  have sq : (X + C (C y) : BiPoly K)^2 = X^2 + C ((C y)^2) := by
    rw [add_pow_char _ _ 2, map_pow]
  have fourth : (X + C (C y) : BiPoly K)^4 = X^4 + C ((C y)^4) := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq, add_pow_char _ _ 2, ← pow_mul, ← map_pow,
      ← pow_mul]
  have mid : (taylor (C y) D.f1).coeff 2 = D.gj 1 := by
    have constCoeff (n : ℕ) : (((C (C y) : BiPoly K)^n).coeff 2) = 0 := by
      rw [← map_pow (C : K[X] →+* BiPoly K), coeff_C]
      rfl
    rw [taylor_apply, D.f1_eq_sum, Fin.sum_univ_three]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [sq, fourth, mul_add, coeff_add, coeff_C_mul_X_pow]
    rw [constCoeff, constCoeff, mul_zero, mul_zero, add_zero, add_zero]
  rw [← mid]
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  exact (D.local_biMult_f0_f1 i).2 n 2 (by omega)

theorem order_three_middle_dvd {D : KerD45Data} (i : I) (three : D.k i=3) :
    (X-C (BinaryIRSProfile.domain i))^3 ∣ D.gj 1 := by
  have h := native_middle_contact (D := D) i
  rw [three] at h
  exact h

theorem native_slope_divisibility_of_flat_lift {D : KerD45Data} (i : I) (n : ℕ) (small : n≤8)
    (liftY : K[X]) (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i))
    (raw : (X-C (BinaryIRSProfile.domain i))^n ∣ D.f1.eval (C (D.y i))) :
    (X-C (BinaryIRSProfile.domain i))^n ∣ D.f1.eval liftY := by
  rw [← taylor_coeff_zero] at raw ⊢
  exact taylor_coeff_congr_dvd D.f1 liftY (C (D.y i)) _ 0
    ((pow_dvd_pow _ small).trans lift) raw

theorem native_horizontal_slope_contact_flat_lift {D : KerD45Data} (i : I)
    (small : D.k i ≤ 4) (liftY : K[X])
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1) ∣ D.f1.eval liftY := by
  rw [← taylor_coeff_zero]
  apply taylor_coeff_congr_dvd D.f1 liftY (C (D.y i)) _ 0 ((pow_dvd_pow _ (by omega)).trans lift)
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  exact (D.local_biMult_f0_f1 i).2 n 0 (by omega)

private theorem shifted_f0_coefficients (D : KerD45Data) (y : K) :
    (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
    (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y := by
  have noShift (j : ℕ) : (taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j := by
    have e := spatial_shift_coeff D.f0 0 y j
    simpa only [map_zero,zero_add,comp_X] using e
  rw [noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
  constructor <;>
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
    norm_num [gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp] <;> ring

/-- Preserve all three differentiated contact bounds while substituting a
flat polynomial ordinate. The plane denominator may vanish at the node. -/
theorem native_derivative_contacts_of_flat_lift {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (small : D.k i ≤ 4) (liftY : K[X]) (flat : liftY.derivative = 0)
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    let z := X-C (BinaryIRSProfile.domain i)
    let δ := S.p.comp (X^2)
    let U := S.R+δ*liftY
    (z^(2*D.k i)*δ ∣ ((D.f1.eval liftY)*U).derivative) ∧
    (z^(2*D.k i-2)*δ ∣ (D.gj 1*U).derivative) ∧
    (z^(2*D.k i-4)*δ ∣ (D.gj 2*U).derivative) := by
  dsimp only
  let z := X-C (BinaryIRSProfile.domain i)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*liftY
  have each (j : Fin 3) : (D.gj j*U).derivative =
      δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*liftY) := by
    unfold U
    rw [mul_add, derivative_add, syzygy_derivative S j]
    simp only [derivative_mul, show δ.derivative = 0 from derivative_comp_square _, flat,
      zero_mul, mul_zero, add_zero]
    ring
  have main : ((D.f1.eval liftY)*U).derivative = δ*(D.f0.eval liftY) := by
    rw [D.f1_eq_sum, D.f0_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, ← gj_derivative]
    norm_num only [Nat.reduceMul, Nat.reduceAdd, pow_zero, pow_one, mul_one]
    have eq : (D.gj 0+D.gj 1*liftY^2+D.gj 2*liftY^4)*U =
        D.gj 0*U+(D.gj 1*U)*liftY^2+(D.gj 2*U)*liftY^4 := by ring
    rw [eq, derivative_add, derivative_add, derivative_mul (f := D.gj 1*U),
      derivative_mul (f := D.gj 2*U), each 0, each 1, each 2]
    simp only [derivative_square, derivative_fourth, mul_zero, add_zero]
    ring
  have dc := native_even_ordinate_contact_flat_lift i 0 (Or.inl rfl) small liftY lift
  rw [taylor_coeff_zero, Nat.sub_zero] at dc
  obtain ⟨h1, h2⟩ := shifted_f0_coefficients D (D.y i)
  have dm (j : Fin 3) (n : ℕ) (nle : n ≤ 8)
      (h : z^n ∣ (D.Pj j).comp (X^2)+(D.gj j).derivative*C (D.y i)) :
      z^n ∣ (D.Pj j).comp (X^2)+(D.gj j).derivative*liftY := by
    have d : z^n ∣ (D.gj j).derivative*(liftY-C (D.y i)) :=
      dvd_mul_of_dvd_right ((pow_dvd_pow z nle).trans lift) _
    convert dvd_add h d using 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [main, mul_comm (z^(2*D.k i)) δ]
    exact mul_dvd_mul_left _ dc
  · rw [each 1, mul_comm (z^(2*D.k i-2)) δ]
    apply mul_dvd_mul_left δ
    apply dm 1 _ (by omega)
    rw [← h1]
    exact native_even_ordinate_contact i 2 (Or.inr (Or.inl rfl))
  · rw [each 2, mul_comm (z^(2*D.k i-4)) δ]
    apply mul_dvd_mul_left δ
    apply dm 2 _ (by omega)
    rw [← h2]
    exact native_even_ordinate_contact i 4 (Or.inr (Or.inr rfl))



section Chart
variable {F : Type*} [Field F] [CharP F 2]



end Chart






section OriginalChart
variable {F : Type*} [Field F] [CharP F 2]





end OriginalChart





end ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile

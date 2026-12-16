import ProximityPrize.SubmissionLower.Elim87

/-! A fourth jet for the exceptional second-derivative moving graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4 MvPolynomial
open scoped Polynomial BigOperators
open P0_9_4 (dotted dotted_weight)

abbrev V := Option SeedVar
abbrev R := MvPolynomial V GenericX
def ρ (i : SeedVar) : V := i.elim none (fun j => some (some j))
def y : V := some none
def swap : Equiv V V := Equiv.swap none y
theorem ρ_eq : ρ = swap ∘ some := by
  funext i
  cases i with
  | none => exact (Equiv.swap_apply_right none y).symm
  | some i => simp [ρ,swap,Equiv.swap_apply_def,y]
theorem inj : Function.Injective ρ := by
  rw [ρ_eq]
  exact swap.injective.comp (Option.some_injective SeedVar)
abbrev up : GenericRow →ₐ[GenericX] R := rename ρ
theorem up_irr (f : GenericRow) (hf:Irreducible f) : Irreducible (up f) := by
  let e := optionEquivLeft GenericX SeedVar
  have eq : e (rename some f) = Polynomial.C f := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C c => simp [e]
    | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
    | mul_X f j ih => rw [map_mul,map_mul,map_mul,ih,rename_X,optionEquivLeft_X_some]
  have hi : Irreducible (rename some f) := by
    apply (MulEquiv.irreducible_iff e).mp
    rw [eq]
    exact (Polynomial.prime_C_iff.mpr hf.prime).irreducible
  have hr := (MulEquiv.irreducible_iff (renameEquiv GenericX swap)).mpr hi
  rwa [renameEquiv_apply,rename_rename,← ρ_eq] at hr

theorem up_deg (f:GenericRow) (i:SeedVar) : (up f).degreeOf (ρ i) = f.degreeOf i := by
  rw [← weightedTotalDegree_piSingle,weightedTotalDegree_rename_of_injective inj,
      ← weightedTotalDegree_piSingle]
  congr 1
  funext j
  simp [Function.comp, Pi.single_apply, inj.eq_iff]

theorem up_zero (f:GenericRow) : (up f).degreeOf y = 0 := by
  rw [← weightedTotalDegree_piSingle,weightedTotalDegree_rename_of_injective inj]
  have hz : (Pi.single y (1:ℕ)) ∘ ρ = 0 := by
    funext j
    cases j <;> simp [Function.comp,Pi.single_apply,ρ,y]
  rw [hz]
  simp [weightedTotalDegree,Finsupp.weight_apply]

def diff (r A:GenericRow) : R :=
  up (dotted r A) + C 3 * (MvPolynomial.X y * pderiv (ρ (some 2)) (up A))

theorem diff_prim {f r : GenericRow} (hf:Irreducible f) (ht:0 < f.degreeOf (some 2))
    (hl:f.degreeOf (some 2) ≤ 1) (a:GenericX) (ha:a≠0) :
    IsRelPrime (up f) (diff r (C a * f)) := by
  apply (up_irr f hf).isRelPrime_iff_not_dvd.mpr
  have hd : (up f).degreeOf (ρ (some 2)) = 1 := (up_deg f _).trans (by omega)
  have hc : (3:GenericX) ≠ 0 := by
    change ((3:ℕ) : GenericX) ≠ 0
    exact fun h => (by decide : ¬ K1.p ∣ 3) ((CharP.cast_eq_zero_iff GenericX K1.p _).mp h)
  let d := pderiv (ρ (some 2)) (up f)
  have hd0 : d ≠ 0 := pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [hd]; norm_num)
  have hg : pderiv y (diff r (C a * f)) = C (3*a) * d := by
    have hz : pderiv y d = 0 := pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le _ _ _).trans_eq (up_zero f)))
    unfold diff
    rw [map_add,pderiv_eq_zero_of_degreeOf_eq_zero (up_zero _),zero_add,pderiv_C_mul,
      map_mul up,rename_C,pderiv_C_mul]
    change C 3 * pderiv y (MvPolynomial.X y * (C a * d)) = _
    rw [pderiv_mul,pderiv_X_self,pderiv_C_mul,hz,mul_zero,mul_zero,add_zero,one_mul,
      map_mul,mul_assoc]
  have hn : C (3*a) * d ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hc ha)) hd0
  have hdeg : (C (3*a) * d).degreeOf (ρ (some 2)) ≤ (up f).degreeOf (ρ (some 2)) - 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_le_sub_one _ _)
  rintro ⟨q,hq⟩
  rw [hq,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (up_zero _),zero_mul,zero_add] at hg
  have hnq : pderiv y q ≠ 0 := right_ne_zero_of_mul (hg.symm ▸ hn : up f * pderiv y q ≠ 0)
  rw [← hg,degreeOf_mul_eq (up_irr f hf).ne_zero hnq] at hdeg
  omega

end Koala6987
end

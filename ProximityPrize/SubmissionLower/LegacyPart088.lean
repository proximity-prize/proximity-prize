-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart087

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
omit [IsDomain A] [IsFractionRing A L] in
theorem back (x y z t : L) : dominates A (arrow x y z t) (arrow x y z 0) := by
  intro a ha i
  rw [arrow_zero,form]
  by_cases hi : i = 3
  · rw [hi]
    simp [coeff_mul_X]
  have he := ha i
  rw [arrow,form,coeff_add,coeff_C_mul_X_pow,ite_eq_right hi,add_zero] at he
  exact he
omit [IsDomain A] [IsFractionRing A L] in
theorem last_w (x y z t : L) : dominates A (arrow x y z t) (C t) := by
  intro a ha i
  have ht : a*t ∈ (ι).range := by
    have he := ha 3
    simp only [arrow,form,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_mul_X,
      Nat.reduceEqDiff,ite_true,ite_false,zero_add,add_zero] at he
    exact he
  rw [coeff_C]
  split
  · exact ht
  rw [mul_zero]
  exact Subring.zero_mem _
section Base
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {a b c r q : Polynomial (F[X])} {x y z t G : F[X]} {n : ℕ}
theorem swap_tail [Algebra.EssFiniteType ℤ F[X]]
    (hs : (q.map η).Separable)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hr : r.natDegree ≤ n)
    (hn : G ≠ 0)
    (hd : ∀ i, G ∣ (arrow x y z t * output q.natDegree n q a b c r).coeff i)
    (j : ℕ) : G ∣ (C t * output q.natDegree n q a b c 0).coeff j := by
  let K := FractionRing F[X]
  let M := (q.map η).SplittingField
  have : IsGalois K M := IsGalois.of_separable_splitting_field hs
  let ψ := algebraMap F[X] M
  have hi : Function.Injective ψ := inj_base K
  have hsp : (q.map ψ).Splits := by
    unfold ψ
    rw [IsScalarTower.algebraMap_eq F[X] K M,← Polynomial.map_map]
    exact SplittingField.splits _
  apply global_factor (K:=K) (L:=M) hn hd _ j
  intro O _ _ _ _ _ _ _ _ _
  letI : NormalizedGCDMonoid O := Classical.arbitrary _
  have ee : (arrow x y z t).map ψ = arrow (ψ x) (ψ y) (ψ z) (ψ t) := by
    simp only [arrow,form,Polynomial.map_add,Polynomial.map_mul,map_C,
      Polynomial.map_pow,Polynomial.map_X]
  rw [Polynomial.map_mul,Polynomial.map_mul,ee,map_C]
  apply (last_w (A:=O) (ψ x) (ψ y) (ψ z) (ψ t)).mul
  have hh (p : Polynomial F[X]) (h : p.natDegree ≤ n) :
      (output q.natDegree n q a b c p).map ψ =
        C ((q.map ψ).leadingCoeff^n) * ((q.map ψ).roots.map fun u =>
        arrow (eval u (a.map ψ)) (eval u (b.map ψ))
          (eval u (c.map ψ)) (eval u (p.map ψ))).prod := by
    rw [output_map,← natDegree_map_eq_of_injective hi q]
    exact output_product (natDegree_map_le.trans ha) (natDegree_map_le.trans hb)
      (natDegree_map_le.trans hc) (natDegree_map_le.trans h) hsp
  rw [hh _ hr,hh _ (by simp)]
  apply (dominates.refl _ _).mul
  apply dominates.list
  intro u _
  simp only [Polynomial.map_zero,eval_zero]
  exact back _ _ _ _
end Base
end Koala73.Polar
end
end

-- Ported from Harry0597 (65f503b22)
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
noncomputable section
namespace Koala29.Contact
open Polynomial Module

private theorem det_ne_of_zero_kernel {S : Type*} [CommRing S] [IsDomain S]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module S V] [Module S W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι S V) (c : Basis ι S W) (L : V →ₗ[S] W)
    (hk : ∀ x, L x = 0 → x = 0) :
    (L.toMatrix b c).det ≠ 0 := by
  intro h
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let x := b.equivFun.symm v
  have he : b.equivFun x = v := b.equivFun.apply_symm_apply v
  have hy : L x = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    change (c.repr (L x) : ι → S) = 0
    rw [← LinearMap.toMatrix_mulVec_repr b c]
    rw [← he] at hv
    exact hv
  exact hv0 (he.symm.trans ((congrArg b.equivFun (hk x hy)).trans (map_zero b.equivFun)))

theorem resultant_ne_of_relPrime {S : Type*} [CommRing S] [IsDomain S]
    [DecompositionMonoid S[X]] {f g : S[X]} {q : ℕ}
    (hf : f ≠ 0) (hr : IsRelPrime f g) (hg : g.natDegree ≤ q) :
    resultant f g f.natDegree q ≠ 0 := by
  unfold resultant
  rw [← toMatrix_sylvesterMap' f g le_rfl hg]
  apply det_ne_of_zero_kernel
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
  have he : f*y + g*x = 0 := congrArg Subtype.val h
  have hd : f ∣ g*x := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hzero : x = 0 := eq_zero_of_dvd_of_degree_lt (hr.dvd_of_dvd_mul_left hd) (by
    rw [degree_eq_natDegree hf]
    exact mem_degreeLT.mp hx)
  rw [hzero,mul_zero,add_zero] at he
  exact Prod.ext (Subtype.ext hzero) (Subtype.ext ((mul_eq_zero.mp he).resolve_left hf))

theorem resultant_ne_of_isRelPrime {K : Type*} [Field K] {R P : K[X][X]} {q : ℕ}
    (hR : 0 < R.natDegree) (hP : P.natDegree ≤ q) (hp : IsRelPrime R P) :
    resultant R P R.natDegree q ≠ 0 :=
  resultant_ne_of_relPrime (ne_zero_of_natDegree_gt hR) hp hP

theorem resultant_ne_of_factor {K : Type*} [Field K] {R P Q : K[X][X]} {q : ℕ}
    (hR : 0 < R.natDegree) (hP : P.natDegree ≤ q) (hp : IsRelPrime P Q) (hd : R ∣ Q) :
    resultant R P R.natDegree q ≠ 0 :=
  resultant_ne_of_isRelPrime hR hP (hp.symm.of_dvd_left hd)
end Koala29.Contact
end

namespace Koala29.Contact
open Polynomial

theorem coprime_map {K E : Type*} [Field K] [Field E] {P Q : K[X][X]} {ρ : K[X] →+* E}
    (hρ : Function.Injective ρ) (hq : 0 < Q.natDegree) (hp : IsRelPrime Q P) :
    IsCoprime (Q.map ρ) (P.map ρ) := by
  have hq' : 0 < (Q.map ρ).natDegree := by
    rw [natDegree_map_eq_of_injective hρ]
    exact hq
  by_contra bad
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl (ne_zero_of_natDegree_gt hq'),bad⟩
  rw [natDegree_map_eq_of_injective hρ,natDegree_map_eq_of_injective hρ,
    resultant_map_map] at hz
  exact resultant_ne_of_isRelPrime hq le_rfl hp (hρ (hz.trans (map_zero ρ).symm))

theorem cancel_numerator {K E : Type*} [Field K] [Field E] {P Q : K[X][X]} {ρ : K[X] →+* E}
    {δ : E[X]} (hρ : Function.Injective ρ) (hq : 0 < Q.natDegree) (hp : IsRelPrime Q P)
    (hd : Q.map ρ ∣ δ * (P.map ρ)^2 * derivative (Q.map ρ)) :
    Q.map ρ ∣ δ * derivative (Q.map ρ) := by
  have hc : IsCoprime (Q.map ρ) ((P.map ρ)^2) := (coprime_map hρ hq hp).pow_right
  rw [mul_comm δ,mul_assoc] at hd
  exact hc.dvd_of_dvd_mul_left hd

end Koala29.Contact

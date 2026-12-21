import ProximityPrize.SubmissionLower.ProofSlimRelation7054

set_option autoImplicit false
set_option Elab.async false

section SlimThicker7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {P I J : Ideal R} {d n : ℕ}

theorem finite_thick [Algebra.FiniteType k R] [Module.Finite k (R ⧸ P)]
    (h : P ^ n ≤ J) : Module.Finite k (R ⧸ J) := by
  have hh : Algebra.IsIntegral k (R ⧸ J) := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,hq,he⟩ := Algebra.IsIntegral.isIntegral (R:=k) (Ideal.Quotient.mk P y)
    refine ⟨q^n,hq.pow n,?_⟩
    change Polynomial.aeval ((Ideal.Quotient.mkₐ k J) y) (q^n) = 0
    change Polynomial.aeval ((Ideal.Quotient.mkₐ k P) y) q = 0 at he
    rw [Polynomial.aeval_algHom_apply,map_pow]
    rw [Polynomial.aeval_algHom_apply] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.pow_mem_pow
      (Ideal.Quotient.eq_zero_iff_mem.mp he) _))
  exact Algebra.IsIntegral.finite

lemma thick_strict [IsNoetherianRing R] (hi : I.IsPrime) (hlt : I < P)
    (hp : P.IsPrime) (n : ℕ) : ¬ P^n ≤ I ⊔ P^(n+1) := by
  intro h
  have h' : (P^n : Submodule R R) ≤ I ⊔ P • (P^n : Submodule R R) := by
    rw [pow_succ'] at h
    exact h
  obtain ⟨r,hr,h0⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian (P^n : Submodule R R)) le_rfl h'
  have h1 : r ∉ I := by
    intro hm
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr ((P.sub_mem_iff_right (hlt.le hm)).mp hr))
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp (show ¬ (P : Set R) ⊆ I from hlt.not_ge)
  have ht : r*a^n ∈ I := h0 (Submodule.smul_mem_pointwise_smul (a^n) r (P^n : Submodule R R)
    (Ideal.pow_mem_pow ha n))
  exact hn (hi.mem_of_pow_mem n ((hi.mem_or_mem ht).resolve_left h1))

end Slim

end
end Koala7054

end SlimThicker7054

section SlimMass7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {P I J : Ideal R} {d n : ℕ}


lemma add_layer [Module.Finite k (R ⧸ I)] (hm : P.IsMaximal) (ht : P^n ≤ I)
    (hl : I ≤ J) {z : R} (hz : z ∈ J) (hi : z ∉ I) (ha : ∀ a ∈ P, a*z ∈ I) :
    Module.finrank k (R ⧸ J) + Module.finrank k (R ⧸ P) ≤ Module.finrank k (R ⧸ I) := by
  let l := (Ideal.Quotient.factorₐ k hl).toLinearMap
  have hs : Function.Surjective l := Ideal.Quotient.factor_surjective hl
  let u := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (LinearMap.mulRight k z)
  have he : ∀ a, u a = Ideal.Quotient.mk I (a*z) := fun _ => rfl
  have hr : P.restrictScalars k ≤ u.ker := by
    intro a h
    rw [LinearMap.mem_ker,he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha a h)
  let f : R ⧸ P →ₗ[k] R ⧸ I := (P.restrictScalars k).liftQ u hr
  have hf : ∀ a, f (Ideal.Quotient.mk P a) = Ideal.Quotient.mk I (a*z) := fun _ => rfl
  have finj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hf,Ideal.Quotient.eq_zero_iff_mem] at h
    by_contra he
    exact hi (cancel_pole hm (fun hh => he (Ideal.Quotient.eq_zero_iff_mem.mpr hh)) ht h)
  have hrk : LinearMap.range f ≤ LinearMap.ker l := by
    rintro a ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker,hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left x hz)
  have hr' := Submodule.finrank_mono hrk
  rw [LinearMap.finrank_range_of_inj finj] at hr'
  have heq := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at heq
  omega

lemma thick_mass [Algebra.FiniteType k R] [IsNoetherianRing R] [Module.Finite k (R ⧸ P)]
    (hm : P.IsMaximal) (hi : I.IsPrime) (hlt : I < P) (n : ℕ) :
    n * Module.finrank k (R ⧸ P) ≤ Module.finrank k (R ⧸ (I ⊔ P^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := thick_strict hi hlt hm.isPrime n
    obtain ⟨z,hz,he⟩ := Set.not_subset.mp (show ¬ ((P^n : Ideal R) : Set R) ⊆
      ((I ⊔ P^(n+1) : Ideal R) : Set R) from h')
    have : Module.Finite k (R ⧸ (I ⊔ P^(n+1))) := finite_thick
      (show P^(n+1) ≤ I ⊔ P^(n+1) from le_sup_right)
    rw [Nat.succ_mul]
    refine (Nat.add_le_add_right ih _).trans (add_layer hm
      (show P^(n+1) ≤ I ⊔ P^(n+1) from le_sup_right)
      (sup_le_sup_left (Ideal.pow_le_pow_right (by omega : n ≤ n+1)) _)
      (Ideal.mem_sup_right hz) he ?_)
    intro a ha
    rw [pow_succ']
    exact Ideal.mem_sup_right (Ideal.mul_mem_mul ha hz)

end Slim

end
end Koala7054

end SlimMass7054

section SlimGrowth7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin 3) L)} {d n m b j : ℕ}

variable {P : Ideal (MvPolynomial (Fin 3) L)} {q : MvPolynomial (Fin 3) L}
    {u k nMax : ℕ}

structure Grow (b m nMax d : ℕ) where
  k : ℕ
  hkd : k ≤ d
  bound : 2*nMax+(k+1)*(k+1) < (k+1)*(2*d+3)
  gain : 2*b+m*k < m*(2*d+3)

lemma growth_false (h : Grow b m nMax d) (hu : 0 < u) (hm : 0 < m)
    (hk : k ≤ h.k) (hq : k*(2*d+3) ≤ 2*u+k*k) (hs : m*u ≤ b*k) : False := by
  have h0 : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    rw [he,mul_zero] at hs
    exact (not_le.mpr (mul_pos hm hu)) hs)
  have ht := Nat.mul_lt_mul_of_pos_left h.gain h0
  have he := Nat.mul_le_mul_left m hq
  have hh := Nat.mul_le_mul_left (m*k) hk
  nlinarith only [ht,he,hh,hs]

theorem Grow.rank [Module.Finite L (MvPolynomial (Fin 3) L ⧸ P)]
    (h : Grow b m nMax d) (hm : 0 < m) (hP : P.IsMaximal)
    (hmax : Module.finrank L (MvPolynomial (Fin 3) L ⧸ P) ≤ nMax)
    (hi : I.IsPrime) (hlt : I < P) (hq : q ∉ I) (hq' : q ∈ I ⊔ P^m)
    (hdeg : q.totalDegree ≤ b) :
    Module.finrank L (MvPolynomial (Fin 3) L ⧸ P) < affineHilbertFunction I d := by
  by_contra! he
  have hk : (layer I d).card ≤ h.k := by
    by_contra! hn
    have hh := slope_lower (Nat.succ_le_of_lt hn) (Nat.succ_le_succ h.hkd)
    exact (not_le.mpr h.bound) (hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (he.trans hmax)) _))
  have : Module.Finite L (MvPolynomial (Fin 3) L ⧸ (I ⊔ P^m)) := finite_thick
    (show P^m ≤ I ⊔ P^m from le_sup_right)
  have h1 := thick_mass (k:=L) hP hi hlt m
  have h2 := slope_cut hi le_sup_left hq hq' hdeg (hk.trans h.hkd)
  have h3 := slope_lower (I:=I) (d:=d) le_rfl ((hk.trans h.hkd).trans (Nat.le_succ _))
  have := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  exact growth_false h Module.finrank_pos hm hk
    (h3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)) (h1.trans h2)

end Slim

end
end Koala7054

end SlimGrowth7054

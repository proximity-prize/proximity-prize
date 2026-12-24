-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart092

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
variable {F : Type*} [Field F] {S H : Finset F}
    {m d : ℕ} {q : Polynomial (Polynomial F)} {l U : F[X]}
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
theorem arrow_ne {x y z t : F} (hz : z ≠ 0) : arrow x y z t ≠ 0 := by
  intro hh
  have he := congrArg (fun p : F[X] => p.coeff 2) hh
  simp [arrow,form,coeff_mul_X] at he
  exact hz he
theorem seed_active {A L : Type*} [CommRing A] [Field L] {q : Polynomial (Polynomial A)}
    {l U : A[X]} (φ : A[X] →+* L) (hi : Function.Injective φ)
    (hs : (q.map φ).Separable) (ht : (q.map φ).Splits)
    (he : q.natDegree = m) (hm : 0 < m) (hl : l ≠ 0) :
    seed m l U q ≠ 0 := by
  intro hn
  have hj := (natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)).trans_eq he
  have hk := (byCoeff_le (speed A) q).trans_eq he
  have h := probe_product l U he hi hj hk
    (show (0 : Polynomial (Polynomial A)).natDegree ≤ m by simp) ht
  rw [← seed,hn,Polynomial.map_zero] at h
  apply (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero m
    (leadingCoeff_ne_zero.mpr hs.ne_zero))) ?_) h.symm
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨y,hy,hyz⟩ := Multiset.mem_map.mp hz
  apply arrow_ne _ hyz
  apply mul_ne_zero (fun h0 => hl (hi (h0.trans (map_zero φ).symm)))
  rw [← derivative_map]
  have hx : eval y (q.map φ) = 0 := isRoot_of_mem_roots hy
  exact hs.aeval_derivative_ne_zero (x:=y) hx
theorem seed_ne (he : q.natDegree = m) (hm : 0 < m) (hl : l ≠ 0)
    (hs : (q.map η).Separable) : seed m l U q ≠ 0 := by
  let L := (q.map η).SplittingField
  let ρ := algebraMap (FractionRing F[X]) L
  have hi := ρ.injective.comp (IsFractionRing.injective F[X] (FractionRing F[X]))
  apply seed_active (ρ.comp η) hi _ _ he hm hl
  · rw [← Polynomial.map_map]
    exact hs.map
  rw [← Polynomial.map_map]
  exact SplittingField.splits _
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [Field L] {m : ℕ} {q r : A[X]}
theorem padded_test {q r : L[X]} (he : q.natDegree = m) (hm : 0 < m)
    (hr : r.natDegree ≤ m) : resultant q r m m ≠ 0 ↔ IsCoprime q r := by
  have hn : q ≠ 0 := by intro h; rw [h,natDegree_zero] at he;omega
  have h := resultant_add_right_deg q r m r.natDegree (m-r.natDegree) le_rfl
  rw [Nat.add_sub_of_le hr] at h
  rw [h,← he,coeff_natDegree,mul_ne_zero_iff]
  exact ⟨fun hx => of_not_not (fun hh => hx.2 (resultant_eq_zero_iff.mpr ⟨.inl hn,hh⟩)),
    fun hc => ⟨pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn),resultant_ne_zero q r hc⟩⟩
theorem via_map (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) (hr : r.natDegree ≤ m) :
    resultant q r m m ≠ 0 ↔ IsCoprime (q.map φ) (r.map φ) := by
  rw [← padded_test ((natDegree_map_eq_of_injective hi q).trans he) hm (natDegree_map_le.trans hr),
    resultant_map_map,ne_eq,ne_eq,map_eq_zero_iff _ hi]
theorem sep_test (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) :
    resultant q (derivative q) m m ≠ 0 ↔ (q.map φ).Separable := by
  have hr : (derivative q).natDegree ≤ m :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans_eq he)
  rw [via_map φ hi he hm hr,← derivative_map]
  rfl
theorem eval_ne_in {q r : L[X]} {x : L} (hc : IsCoprime q r) (hf : q.eval x = 0) :
    r.eval x ≠ 0 := by
  intro h
  obtain ⟨u,v,hu⟩ := hc
  apply zero_ne_one (α:=L)
  have ht := congrArg (eval x) hu
  rwa [eval_add,eval_mul,eval_mul,hf,h,mul_zero,mul_zero,add_zero,eval_one] at ht
theorem eval_ne_test (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) (hr : r.natDegree ≤ m)
    (hc : resultant q r m m ≠ 0) {x : A} (hx : q.eval x = 0) : r.eval x ≠ 0 := by
  have hv := (via_map φ hi he hm hr).mp hc
  have ht : (q.map φ).eval (φ x) = 0 := by rw [eval_map,eval₂_at_apply,hx,map_zero]
  have hh := eval_ne_in hv ht
  rw [eval_map,eval₂_at_apply,ne_eq,map_eq_zero_iff _ hi] at hh
  exact hh
end Koala73.Polar
end
end

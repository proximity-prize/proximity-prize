-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceNorth046
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
abbrev Exp4 := Fin 4 →₀ ℕ
def reindex (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) : Law :=
  ∑ d ∈ S, monomial (f d) (H.coeff d)
variable {H : Law} {S : Finset Exp4} {f : Exp4 → Exp4} {d : Exp4} {i : Fin 4} {k : ℕ}
theorem reindex_coeff (hf : Set.InjOn f S) (hd : d ∈ S) :
    (reindex H S f).coeff (f d) = H.coeff d := by
  rw [reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro u hu hne
  rw [coeff_monomial,ite_eq_right (fun he => hne (hf hu hd he))]
theorem reindex_ne (hf : Set.InjOn f S) (hd : d ∈ S) (hh : d ∈ H.support) :
    reindex H S f ≠ 0 := by
  have hc := reindex_coeff (H := H) hf hd
  intro hz
  simp only [hz,AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hh) hc.symm
theorem reindex_degree (hc : ∀ d ∈ S, f d i ≤ k) : degreeOf i (reindex H S f) ≤ k := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro u hu
  unfold reindex at hu
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp (support_sum hu)
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  · rw [mem_singleton] at he
    exact he ▸ hc d hd
theorem reindex_eval (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) (P : Fin 4 → XField) :
    eval P (reindex H S f) =
      ∑ d ∈ S, H.coeff d * (P 0 ^ f d 0 * P 1 ^ f d 1 * P 2 ^ f d 2 * P 3 ^ f d 3) := by
  rw [reindex,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
def packExp (d : Exp4) : Exp4 :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d : Exp4) : packExp d 0 = d 0 := by simp [packExp]
@[simp] theorem packExp1 (d : Exp4) : packExp d 1 = d 1 := by simp [packExp]
@[simp] theorem packExp2 (d : Exp4) : packExp d 2 = 0 := by simp [packExp]
@[simp] theorem packExp3 (d : Exp4) : packExp d 3 = tag d := by simp [packExp]
def pack (H : Law) : Law := reindex H H.support packExp
theorem pack_ne (hm : degreeOf 2 H < p) (hn : H ≠ 0) : pack H ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  refine reindex_ne ?_ hd hd
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0 (H : Law) : degreeOf 0 (pack H) ≤ degreeOf 0 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp0]
  exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1 (H : Law) : degreeOf 1 (pack H) ≤ degreeOf 1 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp1]
  exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2 (H : Law) : degreeOf 2 (pack H) = 0 := by
  exact Nat.eq_zero_of_le_zero (reindex_degree fun d _ => (packExp2 d).le)
theorem pack_degree3 (H : Law) : degreeOf 3 (pack H) ≤ seedDegree H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp3]
  exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
    (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval (H : Law) (u v : XField) (z : K) :
    eval ![u,v,0,seed z] (pack H) = eval ![u,v,seed z,seed (σ z)] H := by
  rw [pack,reindex_eval,eval_eq' _ H]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
  change H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ tag d) =
    H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ d 2 * seed (σ z) ^ d 3)
  rw [seed_frob,tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem pack_scalar (hv : degreeOf 1 H = 0) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (pack H) = eval (point g z) H := by
  rw [Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
  rfl
theorem Input.value_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    {D E : ℕ} (hd : degreeOf 0 H ≤ D) (hv : degreeOf 1 H = 0)
    (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E) (hlo : 2 ≤ D) (hhi : D ≤ 448)
    (hh : Counts g Γ H) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.scalar_small hΓ (pack_ne hm hn)
    (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
    ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
  intro z hz
  rw [pack_scalar hv]
  exact hh z hz
end Quartz71
end
end

/- QuartzTwist -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {z : K}
theorem jet_index (hd : d ∈ H.support) : d 0 + d 1 ≤ jetDegree H := by
  have h : Finsupp.weight ![1,1,0,0] d ≤ jetDegree H := Finset.le_sup hd
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
  simpa using h
def atom (H : Law) (i j : ℕ) (z : K) : XField := (slice H i j).eval (seed z)
theorem atom_sum (H : Law) (i j : ℕ) (z : K) :
    atom H i j z = ∑ d ∈ sliceSupport H i j, H.coeff d *
      (seed z ^ d 2 * seed (σ z) ^ d 3) := by
  simp only [atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
    pow_mul,seed_frob]
end Quartz71
end
end
end Twice

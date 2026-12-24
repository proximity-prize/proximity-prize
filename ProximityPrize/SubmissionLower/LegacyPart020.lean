-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart019

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
abbrev Blocks (b : σ → ι) := BoxExps b 1
def unitExp (b : σ → ι) (j : σ) : Blocks b := ⟨Finsupp.single j 1,
  fun i => by rw [Finsupp.weight_single,one_smul]; unfold colour; split <;> decide⟩
def seg (b : σ → ι) : MvPolynomial (Blocks b) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def segPoint (b : σ → ι) (x : σ → k) : Blocks b → k :=
  fun i => eval x (monomial i.val 1)
omit [Fintype σ] [Fintype ι] in
theorem seg_X (i : Blocks b) :
    seg b (X i : MvPolynomial (Blocks b) k) = monomial i.val 1 := by simp [seg]
omit [Fintype σ] [Fintype ι] in
theorem seg_unit (j : σ) : seg b (X (unitExp b j) : MvPolynomial (Blocks b) k) = X j := by
  rw [seg_X]; rfl
omit [Fintype σ] [Fintype ι] in
@[simp] theorem seg_coord (x : σ → k) (j : σ) : segPoint b x (unitExp b j) = x j :=
  by change eval x (X j) = _; rw [eval_X]
omit [Fintype σ] [Fintype ι] in
theorem segPoint_inj (b : σ → ι) : Function.Injective (segPoint (k := k) b) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (unitExp b j)
omit [Fintype σ] [Fintype ι] in
theorem seg_eval (x : σ → k) (Q : MvPolynomial (Blocks b) k) :
    eval (segPoint b x) Q = eval x (seg b Q) := by
  have he : (aeval (segPoint b x) : MvPolynomial (Blocks b) k →ₐ[k] k) = (aeval x).comp (seg (k := k) b) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,seg_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
omit [Fintype σ] [Fintype ι] in
theorem seg_surj (b : σ → ι) : Function.Surjective (seg (k := k) b) := by
  have he : (seg (k := k) b).comp (rename (unitExp b)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,seg_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem seg_monomial {a : σ →₀ ℕ} (ha : InBox b n a) (c : k) :
    ∃ Q : MvPolynomial (Blocks b) k, Q.totalDegree ≤ n ∧ seg b Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      ext j
      have h₀ := ha (b j)
      rw [restrict_weight] at h₀
      have hh := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h₀)
      exact congrArg (fun g : Block b (b j) →₀ ℕ => g ⟨j,rfl⟩) hh
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := ha.split
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * X ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,seg_X,he,monomial_mul_monomial,mul_one]
theorem seg_lift {p : R} (hp : ∀ i, WeightCap (colour b i) n p) :
    ∃ Q : MvPolynomial (Blocks b) k, Q.totalDegree ≤ n ∧ seg b Q = p := by
  choose f hf he using fun a : ↥p.support => seg_monomial (b := b) (n := n) (a := a.val)
    (fun i => hp i _ a.property) (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem seg_weight {Q : MvPolynomial (Blocks b) k} (hq : Q.totalDegree ≤ n) (i : ι) :
    WeightCap (colour b i) n (seg b Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show seg b (C (Q.coeff a)) = C (Q.coeff a) from (seg b).commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset (Blocks b),
      WeightCap (colour b i) (∑ j ∈ S, a j) (∏ j ∈ S, seg b (X j ^ a j : MvPolynomial (Blocks b) k)) from
    (hw _).mono hb
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,seg_X]
    have hw : WeightCap (colour b i) 1 (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact j.property i
    exact ((hw.pow _).mono (by simp)).mul ih
end Koala73.Geometry
end
end

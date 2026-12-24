-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart023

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
abbrev lineLift (b : σ → ι) : R →ₐ[k] MvPolynomial (Blocks b) k := rename (unitExp b)
theorem InBox.one_degree {a : σ →₀ ℕ} (h : InBox b 1 a) :
    Finsupp.degree a ≤ Fintype.card ι := by
  calc
    Finsupp.degree a = ∑ i, Finsupp.weight (colour b i) a := by
      simp_rw [Finsupp.weight_eq_sum]
      rw [sum_comm,Finsupp.degree_eq_sum]
      simp [colour]
    _ ≤ ∑ _i : ι, 1 := sum_le_sum (fun i _ => h i)
    _ = _ := by simp
variable {T : Finset (σ → k)} {P : Ideal (MvPolynomial (Blocks b) k)}
  {B : ℚ}
omit [Fintype σ] [Fintype ι] in
theorem seg_back (x : σ → k) (p : R) :
    eval (segPoint b x) (lineLift b p) = eval x p := by
  rw [lineLift, eval_rename]
  have he : segPoint b x ∘ unitExp b = x := by ext i; simp
  rw [he]
omit [Fintype σ] [Fintype ι] in
theorem seg_back_thick {x : σ → k} :
    thick x n ≤ (thick (segPoint b x) n).comap (lineLift b) := by
  have hm : (thick x 1).map (lineLift b) ≤ thick (segPoint b x) 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap,thick_one,aeval_eq_eval,seg_back,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [←Ideal.map_le_iff_le_comap,thick_eq_pow x n,thick_eq_pow (segPoint b x) n,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
theorem Concentrated.graph_axis (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) (i : Blocks b) :
    X i - lineLift b (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,seg_back]
    exact sub_self _
  · have he : (lineLift b (monomial i.val (1:k))).totalDegree ≤ Fintype.card ι :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (InBox.one_degree i.property))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem Concentrated.graph_mod (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) (Q : MvPolynomial (Blocks b) k) :
    Q - lineLift b (seg b Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((lineLift b).comp (seg b)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,seg_X]
    exact Ideal.Quotient.eq.mpr (h.graph_axis hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
theorem Concentrated.graph_le (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) : graph b k ≤ P := by
  intro Q hQ
  have he := h.graph_mod hc hd Q
  rwa [RingHom.mem_ker.mp hQ,map_zero,sub_zero] at he
end Koala73.Geometry
end
end

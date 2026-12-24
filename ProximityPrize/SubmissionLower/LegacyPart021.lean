-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart020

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
def graph (b : σ → ι) (k : Type*) [Field k] := RingHom.ker (seg (k := k) b)
theorem graph_dim (b : σ → ι) : dim (graph b k) = Nat.card σ := by
  let g : MvPolynomial (Blocks b) k ⧸ graph b k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (seg b) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (graph b k) p) = Ideal.Quotient.mk ⊥ (seg b p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := seg_surj b x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,graph,RingHom.mem_ker,map_sub]
    exact h
theorem graph_hf (b : σ → ι) (N : ℕ) :
    affineHilbertFunction (graph b k) N ≤
      ∏ i, (N + Fintype.card (Block b i)).choose (Fintype.card (Block b i)) := by
  let V := quotientDegreeLE (graph b k) N
  let e := Ideal.quotientKerAlgEquivOfSurjective (seg_surj (k := k) b)
  let h : V →ₗ[k] R := e.toAlgHom.toLinearMap.comp V.subtype
  let f : V →ₗ[k] (BoxExps b N → k) :=
    LinearMap.pi fun i => (lcoeff k i.val).comp h
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_quotientDegreeLE.mp x.property
    have hv : h x = seg b p := by
      change e x.val = seg b p
      rw [← he]
      exact Ideal.quotientKerAlgEquivOfSurjective_mk _ _
    have hz : h x = 0 := by
      by_contra! hn
      obtain ⟨a,ha⟩ := support_nonempty.mpr hn
      have ht : InBox b N a := by
        rw [hv] at ha
        exact fun i => seg_weight hp i a ha
      exact mem_support_iff.mp ha (congrFun hx (⟨a,ht⟩ : BoxExps b N))
    apply Subtype.ext
    exact e.injective (hz.trans (map_zero e).symm)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,←Nat.card_eq_fintype_card] at hc
  exact hc.trans (exp_card b N).2
omit [Fintype σ] [Fintype ι] in
theorem graph_thick (x : σ → k) (N : ℕ) :
    thick (segPoint b x) N ≤ (thick x N).comap (seg b) := by
  have hm : (thick (segPoint b x) 1).map (seg b) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change seg b p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←seg_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
theorem graph_local (b : σ → ι) (x : σ → k) (N : ℕ) :
    affineHilbertFunction (⊥ : Ideal R) N ≤ localSize (graph b k) (segPoint b x) N := by
  let J := graph b k ⊔ thick (segPoint b x) (N+1)
  let g : MvPolynomial (Blocks b) k ⧸ J →ₐ[k] R ⧸ thick x (N+1) :=
    Ideal.quotientMapₐ _ (seg b) (sup_le (by
      intro p hp
      rw [Ideal.mem_comap]
      rw [RingHom.mem_ker.mp hp]
      exact Ideal.zero_mem _) (graph_thick _ _))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := seg_surj b p
    exact ⟨Ideal.Quotient.mk J q,rfl⟩
  exact (thick_equiv x N).some.finrank_eq.le.trans
    (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem graph_volume (b : σ → ι) (T : Finset (σ → k)) (N : ℕ) :
    T.card * affineHilbertFunction (⊥ : Ideal R) N ≤
      volume (graph b k) (T.image (segPoint b)) N := by
  rw [volume,sum_image (segPoint_inj b).injOn]
  simpa using sum_le_sum (s := T) fun x _ => graph_local b x N
end Koala73.Geometry
end
end

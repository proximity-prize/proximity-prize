import ProximityPrize.SubmissionLower.TarTransfer90
import ProximityPrize.SubmissionLower.TarPack90
import ProximityPrize.SubmissionLower.FrontBranch3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 (L FX atX seedEmbedding liftPoly)
open K1_14_2_4 K1_14_2_4_2
open P1 (K I node p)
open MvPolynomial
variable {n g H : ℕ} {U:Finset K} {s:K→Polynomial K}

theorem slice_count (A:RegularChart U s g H n)
    (hdistinct : Set.InjOn s (U : Set K))
    {a b:ℕ} (ha:0<a) (hb:0<b) {q:SourceRing n} (hq:q∈box n a b) (nz:q∉A.source)
    (V:Finset K) (sub:V⊆U) (van:∀γ∈V, markEval (A.parameter γ) (s γ) q=0) :
    V.card ≤ b * (g * H) + a * H := by
  let D := b * (g * H) + a * H
  let P := linearIdeal a b A.source
  let M := bidegreeMap (Fin n) FX a b
  let v (γ : K) := markedPoint (A.parameter γ) (s γ)
  let point (γ : K) := monomialPoint (bidegreeExponents (Fin n) a b) (v γ)
  have hP : P.IsPrime := A.source_prime.comap M
  let _ : P.IsPrime := hP
  have hdim_eq : (affineHilbertPolynomial P).natDegree =
      (affineHilbertPolynomial A.source).natDegree :=
    natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb _
  have hdim := hdim_eq.trans_le A.source_dim
  have hdeg (h : (affineHilbertPolynomial P).natDegree = 1) : affineDegree P ≤ (D : ℚ) :=
    P0_10R.Bridge.root_embedding n a b (g * H) H ha hb A.source A.source_prime (hdim_eq.symm.trans h) A.slices
  have eval_linear (γ : K) (F : LinearRing n a b) :
      MvPolynomial.aeval (point γ) F = MvPolynomial.aeval (v γ) (M F) := by
    rw [show M = monomialMap FX (bidegreeExponents (Fin n) a b) from
      bidegreeMap_eq_monomialMap a b]
    exact aeval_monomialPoint _ _
  have hpoints (γ : K) (hγ : γ ∈ U) : point γ ∈ zeroLocus FX P := by
    intro F hF
    rw [eval_linear]
    exact A.lies_on γ hγ _ hF
  have hinj : Set.InjOn point (U : Set K) := by
    intro γ hγ η hη heq
    have hv := (monomialPoint_injective (fun i =>
      single_mem_bidegreeExponents ha hb i) : Function.Injective
      (monomialPoint (E := FX) (bidegreeExponents (Fin n) a b))) heq
    exact hdistinct hγ hη (Polynomial.map_injective _ (algebraMap K L).injective
      (IsFractionRing.injective (Polynomial L) FX (congrFun hv none)))

  let Q := bidegreeLift q hq
  have hp:Q∉P:= by
    intro h
    apply nz
    rw [←show M Q=q from bidegreeMap_bidegreeLift q hq]
    exact h
  refine proper_section_card _ point (hinj.mono sub) hp (totalDegree_bidegreeLift_le_one q hq)
    (fun γ hγ => ?_) hdim hdeg
  refine mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoints γ (sub hγ),?_⟩
  rw [eval_linear,show M Q=q from bidegreeMap_bidegreeLift q hq]
  exact van γ hγ
end TarDX

end Band78A1.Chart90
end


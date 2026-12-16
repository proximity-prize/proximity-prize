import ProximityPrize.SubmissionLower.TarSite90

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
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_4
open P1_7_3 (chartResultant_proper)
open P0_10R.Bridge (donor_1_1 donor_1_2 donor_1_3 donor_1_4 donor_1_5)
attribute [-instance] AdjoinRoot.instAlgebra in
theorem active_chart (T : Finset K) (z : K → K) (s : K → (Polynomial K))
    (J : Ideal RootAmbient) (g H : ℕ) (hg : 0 < g) (hgp : g < p) (sd:Set.InjOn s (T:Set K))
    (hcurve : SmallRootCurve J g H) (hinj : Set.InjOn z (T : Set K))
    (hmark : ∀ γ ∈ T, OnRoot J (z γ) (s γ)) :
    ∃ U ⊆ T, (T \ U).card ≤ taylorPower g * H ∧
      ∃ (n:ℕ) (A:RegularChart U s g H n) (W:Type) (_:Field W), Nonempty (Frame A W) := by
  classical
  obtain ⟨hJ, C₀, hC₀, hseed, hsf, hs, hyf, hy⟩ := hcurve
  let : Fact (Irreducible C₀) := ⟨hC₀⟩
  obtain ⟨R⟩ := donor_1_1 C₀ J g hJ hseed hsf hs hg
  obtain ⟨n, A, t, hbase, hpoints, hroots⟩ := donor_1_2 C₀ J g R T z s hmark
  have hheight := donor_1_3 C₀ J g H n R A hg hyf hy
  obtain ⟨hdim, hslices⟩ := donor_1_4 C₀ J g H n R A hheight hyf hy
  let q := chartResultant A.equation g
  let point (γ : K) := baseMark (z γ) (t γ)
  let U := T.filter fun γ => MvPolynomial.aeval (point γ) (parameterInclusion n q) ≠ 0
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hpt : Set.InjOn point (T : Set K) := by
    intro γ hγ η hη heq
    apply hinj hγ hη
    apply seedEmbedding.injective
    exact congrFun heq (Sum.inl 0)
  have hbad_inj : Set.InjOn point ((T \ U : Finset K) : Set K) :=
    hpt.mono (by
      intro γ hγ
      exact (Finset.mem_sdiff.mp hγ).1)
  have hbudget := donor_1_5 n H (chartBase A) (RingHom.ker_isPrime (chartBaseMap A)) hheight q
    (chartResultant_proper A hg hgp) (T \ U) point hbad_inj (by
      intro γ hγ
      obtain ⟨hγT, hγU⟩ := Finset.mem_sdiff.mp hγ
      refine ⟨hbase γ hγT, ?_⟩
      by_contra hn
      exact hγU (Finset.mem_filter.mpr ⟨hγT, hn⟩))
  have hsrc : (chartSource A).IsPrime :=
    ((Ideal.span_singleton_prime R.irreducible.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible)).comap (chartRootMap A)
  refine ⟨U, hU, hbudget.trans (Nat.mul_le_mul_right H (chartResultant_degree A.degree hg)),
    n, ?_⟩
  let C:RegularChart U s g H n:={
    equation := A.equation
    equation_degree := A.degree
    parameter := t
    source := chartSource A
    source_prime := hsrc
    source_dim := hdim
    slices := hslices
    lies_on := fun γ hγ => hpoints γ (hU hγ)
    root := fun γ hγ => hroots γ (hU hγ)
    simple := fun γ hγ => simple_of_resultant A.degree hg (hroots γ (hU hγ)) (Finset.mem_filter.mp hγ).2 }
  obtain ⟨D,hd,dp⟩:=prolong A hg hgp
  refine ⟨C,RootField R, inferInstance,⟨D,Tx R,raw A,⟨hd,?_,dp⟩,raw_zero A,sd.mono hU⟩⟩
  intro a
  simp [raw,Tx,inc,chartRootMap]
end TarDX

end Band78A1.Chart90
end


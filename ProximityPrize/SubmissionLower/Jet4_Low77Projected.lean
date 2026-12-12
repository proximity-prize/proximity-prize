import ProximityPrize.SubmissionLower.Jet4_Low77CutGeometry
import ProximityPrize.SubmissionLower.Jet4_Low77Min
import ProximityPrize.SubmissionLower.Jet4_Low77Spec

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset MvPolynomial Koala6977.Low.Last Koala6977.Low.Bank
open K1 (I K)
open K1_13_6 (GenericField GeoJets)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Subcase2b Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound24k

structure Projected {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι) where
  b : Nat
  j : Nat
  wedge : j≤2*b
  cuts : ∀ c : Atom.Cut, Atom.check c=true → c.mu*CAP_UNIT<ctx.M → c.k≤c.u*b+c.v*j
  pay : ∀ r b' j', b'≤b → j'≤j → rank ctx r ≤ ∑ t : Fin 4321, twoCol b' j' r t

theorem get_projected [Infinite GenericField]
    {w : I → K} {Γ : Finset K} {s : K → Polynomial K} (hm : Messages6977 w Γ s)
    (marks : Ideal GeoJets → Finset K) (ctx : Subcase2bCtx GenericField (Ideal GeoJets))
    (hP : ctx.P = Surface.P) (hw : ctx.w = fun z => (marks z).card)
    (good : ∀ z ∈ ctx.T, GoodSurface2b hm z (marks z)) (card : ∀ z ∈ ctx.T, 2≤(marks z).card) :
    Nonempty (Projected ctx) := by
  classical
  let V r := jetSubmodule24000 GenericField ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
  have phys r : ∀ f ∈ V r, ∀ n ∈ f.support, Physical n :=
    fun f hf n hn => (mem_restrictSupport_iff _).mp hf.1 hn
  have hs r (f : GenJets) (hf : f ∈ V r) :
      f ∈ symPowSubmodule ctx.T Surface.P (fun z hz => Surface.prime_of_good (good z hz)) r := by
    have tr {A B : Ideal GeoJets → Ideal GenJets} (eq : A=B)
        (pa : ∀ z ∈ ctx.T,(A z).IsPrime) (pb : ∀ z ∈ ctx.T,(B z).IsPrime) :
        symPowSubmodule ctx.T A pa r = symPowSubmodule ctx.T B pb r := by subst B;rfl
    rw [←tr hP ctx.hP (fun z hz => Surface.prime_of_good (good z hz))]
    exact hf.2
  have nc (z) (hz : z ∈ ctx.T) (f : GenJets) (hf : f ∈ Surface.P z) (hn : f ≠ 0) :
      2≤(shape4 f).j ∧ 1≤(shape4 f).b := ctx.hnoncyl z hz f (hP ▸ hf) hn
  rcases Surface.surface_divisibility hm ctx.T marks good with zero | ⟨gen,hgens,hmem,hdiv⟩
  · let a : Coeff GenericField := monomial (Finsupp.single (0 : Fin 3) K1.p) 1
    have ha : a ≠ 0 := by simp [a]
    have hb : a.weightedTotalDegree wB = K1.p := by
      simp [a,weightedTotalDegree,support_monomial,wB,Finsupp.weight_single,smul_eq_mul]
    refine ⟨⟨K1.p,0,Nat.zero_le _,?_,?_⟩⟩
    · intro c hc _
      simp only [Atom.check,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact (hc.1.1.1.2.le.trans (Nat.le_mul_of_pos_left _ hc.1.1.1.1.1.1)).trans (Nat.le_add_right _ _)
    · intro r b j hb' hj'
      apply two_rank (V r) (phys r) a ha r b j (hb ▸ hb') (hj'.trans (Nat.zero_le _))
      intro f hf hn
      rw [Nat.sub_eq_zero_of_le (zero f hn (Kill.deg3_small hf.1) r (hs r f hf)),pow_zero]
      exact one_dvd _
  · let a := ∏ q ∈ ctx.T.image Surface.Q, gen q
    have ha : a ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => (hgens q hq).1.ne_zero)
    have hz := shape4_j_le_two_b_add_t (incl a)
    have he : (shape4 (incl a)).t=0 := incl_last _
    rw [(Projection.incl_bj a).1,(Projection.incl_bj a).2,he,Nat.add_zero] at hz
    refine ⟨⟨a.weightedTotalDegree wB,a.weightedTotalDegree wJ,hz,?_,?_⟩⟩
    · intro c hc hm'
      apply Surface.product_cut hm ctx.T marks good card nc gen hgens c hc
      simpa [Subcase2bCtx.M,Subcase2bCtx.mass,hw,CAP_UNIT] using hm'
    · intro r b j hb hj
      exact two_rank (V r) (phys r) a ha r b j hb hj
        (fun f hf hn => hdiv f hn (Kill.deg3_small hf.1) r (hs r f hf))

end Koala6977.Low.Primary

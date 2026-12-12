import ProximityPrize.SubmissionLower.Jet4_Low77Atoms
import ProximityPrize.SubmissionLower.Jet4_Low77Surface

set_option Elab.async false

namespace Koala6977.Low.Surface
open Finset MvPolynomial Koala6977.Low.Last Koala6977.Low.Projection Koala6977.Low.Atom
open K1 (I K)
open K1_13_6 (GenericField GeoJets)
open Koala6978.Jet4.Subcase2b Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Descent (Messages6977)

theorem product_cut {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (T : Finset (Ideal GeoJets)) (marks : Ideal GeoJets → Finset K)
    (hgood : ∀ z ∈ T, GoodSurface2b hm z (marks z)) (hcard : ∀ z ∈ T, 2 ≤ (marks z).card)
    (hnoncyl : ∀ z ∈ T, ∀ f ∈ P z, f ≠ 0 → 2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b)
    (gen : Ideal (Coeff GenericField) → Coeff GenericField)
    (hg : ∀ q ∈ T.image Q, Prime (gen q) ∧ q = Ideal.span {gen q})
    (c : Cut) (hc : check c=true)
    (hmass : c.mu*10000000000000 < ∑ z ∈ T, (marks z).card) :
    c.k ≤ c.u*(∏ q ∈ T.image Q, gen q).weightedTotalDegree (fun _ => 1) +
      c.v*(∏ q ∈ T.image Q, gen q).weightedTotalDegree (fun i : Fin 3 => i.val) := by
  classical
  have hu := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨⟨⟨⟨⟨⟨hu,hv⟩,hk⟩,hp⟩,hd⟩,hprice⟩,_⟩ := hu
  have hvv : c.k-1 < _ := total_shape_cut T Q gen (fun z => (marks z).card)
    (fun q hq => (hg q hq).1.ne_zero) c.u c.v (c.k-1) (c.den*1920) c.price
    (hprice.trans_lt (Nat.mul_lt_mul_of_pos_left hmass (Nat.mul_pos hd (by decide)))) (by
      intro q hq
      dsimp only
      intro hcost
      let f := incl (gen q)
      have hf : f ≠ 0 := fun h => (hg q hq).1.ne_zero (by simpa [f] using congrArg pres h)
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hq
      have hmz : f ∈ P z := by
        change gen q ∈ Q z
        rw [he]
        apply (congrArg (fun I : Ideal _ => gen q ∈ I) (hg q hq).2).mpr
        exact Ideal.subset_span (Set.mem_singleton _)
      have hj := (hnoncyl z hz f hmz hf).1
      have hbj := shape4_j_le_two_b_add_t f
      have heq : (shape4 f).t=0 := incl_last _
      rw [heq,Nat.add_zero] at hbj
      have hb' : (shape4 f).b ≤ c.u*(shape4 f).b := Nat.le_mul_of_pos_left _ hu
      have hbchar : (shape4 f).b < K1.p := by change c.u*(shape4 f).b+c.v*(shape4 f).j≤c.k-1 at hcost;omega
      have mass := mass_fiber hm T marks hgood hcard gen hg q hq hbchar
      have p := check_atom hc hj hbj hcost
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left c.den mass).trans p)
  omega
end Koala6977.Low.Surface

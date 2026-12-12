import ProximityPrize.SubmissionLower.Jet4_BinaryInvariant
import ProximityPrize.SubmissionLower.Jet4_BinaryJet
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace Koala6977.BinaryLayers
open K1_13 K1_13_6 MvPolynomial Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bRoute Koala6978.Jet4.Descent
open Koala6978.Jet4.Row4Bank24000 Koala6978.Jet4.Subcase2bCertBase24k

noncomputable section

def Minor (P : Ideal GenJets) : Prop :=
  ∃ (f g : GenJets) (j l : Fin 4), f ∈ P ∧ g ∈ P ∧ det (pderiv j) (pderiv l) f g ∉ P

theorem minor_of_nonpower {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (ht : ZP.height = 2) [pr : (ZP.comap genToGeo).IsPrime]
    (hnp : ∀ x : IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo)),
      x ^ K1.p ≠ algebraMap GenericField _ (algebraMap (Polynomial Geom) GenericField Polynomial.X)) :
    Minor (ZP.comap genToGeo) := by
  have _ : Fact K1.p.Prime := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  obtain ⟨i,f,j,g,hf,hdf,hg,hdg,_⟩ := exists_sep_pair_of_nonpower (q := K1.p) hZ ht hnp
  refine ⟨f,rename i.succAbove g,i,i.succAbove j,hf,hg,?_⟩
  have e : pderiv i (rename i.succAbove g) = 0 := by
    rw [pderiv_eq_zero_of_notMem_vars]
    intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact Fin.succAbove_ne i a ha
  rw [det,e,zero_mul,sub_zero,pderiv_rename (show Function.Injective i.succAbove from Fin.succAbove_right_injective)]
  intro bad
  exact (pr.mem_or_mem bad).elim hdf hdg

theorem minor_of_good {w : K1.I → K1.K} {Γ Γ' : Finset K1.K} {s : K1.K → Polynomial K1.K}
    {hm : Messages6977 w Γ s} {ZP : Ideal GeoJets} (g : GoodSurface2b hm ZP Γ') :
    Minor (ZP.comap genToGeo) := by
  have _ : Fact K1.p.Prime := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ := g.hZ_prime
  have _ : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  exact minor_of_nonpower g.hZ_prime g.hZ_ht
    (invariant_nonpower g.hZ_prime g.hF_sep g.hF_inv)

theorem minor_of_length {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (ht : ZP.height = 2)
    (hlen : cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (K1.p : ℕ∞)) :
    Minor (ZP.comap genToGeo) := by
  have _ := hZ
  have _ : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  exact minor_of_nonpower hZ ht (xGen_not_pPow_of_length_lt_p hZ hlen)

end
end Koala6977.BinaryLayers

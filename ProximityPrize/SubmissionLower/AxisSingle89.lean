import ProximityPrize.SubmissionLower.AxisTwo89
import ProximityPrize.SubmissionLower.R6966ProofNativeGraphMarks
import ProximityPrize.SubmissionLower.R6966ProofPadeChart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1_14 K1_14_3 Polynomial Finset
open Pade.Native (Sep sheets parent_witness sheets_iff stable)
open PadeNativeQuotient (Native)
open scoped Polynomial Classical

theorem scalar_row89 {q : Surface} (geo : Parent q)
    (unique : ∀ y v w : SeedClosure, OnSeedFibre q y v → OnSeedFibre q y w → v = w) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ ∃ N : Native G, N.poly ∈ q.asIdeal := by
  obtain ⟨y,v,sh,hit⟩ := parent_witness (parents:={q}) (mem_singleton_self _) geo
  let L' := IntermediateField.adjoin SeedField ({y} : Set Sep)
  have hy : y ∈ L' := IntermediateField.mem_adjoin_simple_self SeedField y
  have fix : ∀ σ : Sep ≃ₐ[L'] Sep, σ v = v := by
    intro σ
    have fixed : σ y = y := σ.commutes ⟨y,hy⟩
    have ss := stable {q} (σ.restrictScalars SeedField) sh
    change sheets {q} (σ y) (σ v) at ss
    rw [fixed] at ss
    obtain ⟨r,rr,hr⟩ := (sheets_iff ..).mp ss
    rw [mem_singleton] at rr
    subst r
    exact Subtype.ext (unique _ _ _ hr hit)
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=L') v).mpr fix
  have vmem : v ∈ L'.toSubalgebra := hu ▸ u.property
  unfold L' at vmem
  rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at vmem
  obtain ⟨b,hb⟩ := vmem
  let G : Pade.Row SeedField := ⟨1,b⟩
  have gp : G.primitive := ⟨one_ne_zero,isCoprime_one_left⟩
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  refine ⟨G,gp,N,(NativeGraphMarks.owner_iff N hit).mpr ?_⟩
  change aeval y b = v at hb
  have h := congrArg (IntermediateField.val (separableClosure SeedField SeedClosure)) hb
  rw [← aeval_algHom_apply] at h
  simp only [G,Pade.Row.map, Polynomial.map_one,eval_one,one_mul,Polynomial.eval_map]
  exact h.symm
@[instance_reducible] private def seedGCD89 : NormalizedGCDMonoid Seeds := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (σ := Fin 2)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Seeds)
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds

theorem irreducible_sheet89 {q : Surface} (geo : Parent q) :
    ∃ H : Equation, ProjectedProduct {q} H ∧ Irreducible H ∧
      Irreducible (H.map (algebraMap Seeds SeedField)) := by
  obtain ⟨y,v,hit,sep,_⟩ := geo.seed_side
  obtain ⟨H,pr,ass⟩ := K1_14_3_7.projected_from_points {q} (singleton_nonempty q)
    (fun _ => y) (fun _ => v) (fun i => (mem_singleton.mp i.property).symm ▸ hit) (fun _ => sep)
  have he : K1_14_3_7.ordinateProduct {q} (fun _ => y) = minpoly SeedField y := by
    unfold K1_14_3_7.ordinateProduct
    rw [Finset.image_const (show ({q} : Finset Surface).attach.Nonempty from
      ⟨⟨q,mem_singleton_self _⟩, mem_attach ..⟩),Finset.prod_singleton]
  rw [he] at ass
  have ir := ass.irreducible_iff.mpr (minpoly.irreducible (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic y)))
  let := seedGCD89
  exact ⟨H,pr,(pr.primitive.irreducible_iff_irreducible_map_fraction_map (K:=SeedField)).mpr ir,ir⟩
end
end Research6966.AxisWitness89

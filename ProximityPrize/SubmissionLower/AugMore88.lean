import ProximityPrize.SubmissionLower.LowMixed6979

/-! Augment the row family by principal primes while retaining all common copies. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}


variable {T:Finset Surface}
private theorem principal_extract88 (f:Jets) (hf:Irreducible f)
    [(principal f).IsPrime] (r:ℕ) (W:Jets)
    (mem:MemSymbolicPower (principal f) r W):f ^ r ∣ W:=
  (mem_maxPow_span_irred_iff hf r W).mp mem


open Koala6977.HigherDetect (curved_of_detect)

private theorem mixedWide88 {wt:Surface → ℕ} (S:Finset Surface) (hp: ∀ P ∈ S,P.IsPrime)
    (test: ∀ P (hP:P ∈ S),@Testable P (hp P hP)) :
    Part41.Losses (Part41.ranks (native S wt hp) jetColumns24000) 765:=by
  let D:=native S wt hp
  let V:=Part41.layer D jetColumns24000
  letI: ∀ r,Module.Finite GenericField (V r):=Part41.layer_finite D jetColumns24000
  let q:S → Surface:=fun i => i.val
  letI: ∀ i,(q i).IsPrime:=fun i => hp i i.property
  obtain ⟨a,b,hab⟩:=joint_test q (fun i => test i i.property)
  have hV (f:Jets) (r:ℕ) :
      f ∈ V r ↔ f.support ⊆ jetColumns24000 ∧ ∀ i ∈ univ,Sym (q i) r f:=by
    rw [show V r = Part41.layer D jetColumns24000 r from rfl,Part41.mem_layer]
    exact and_congr_right fun _ =>
      ⟨fun h i _ => h i i.property,fun h P hP => h ⟨P,hP⟩ (mem_univ _)⟩
  have hc:=curved_of_detect (a:=a) (b:=b) univ q jetColumns24000 columns_down V hV
    (by
      intro i _ j hj x _ hx ha hb
      obtain ⟨f,g,hfg,hn⟩:=hab i
      exact test_step hfg hn hj hx ha hb)
  intro i hi
  have h:=hc (i+1) (by omega) (by omega)
  let n:=Part41.ranks D jetColumns24000
  change ((i+1:ℕ):ℤ) * ((n (i+1):ℤ) - (n (i+2):ℤ)) ≤
    (((i+1:ℕ):ℤ)+1) * ((n i:ℤ) - (n (i+1):ℤ)) at h
  have anti:Antitone n:=Part41.ranks_anti D jetColumns24000
  change (i+1) * (n (i+1) - n (i+2)) ≤ (i+2) * (n i - n (i+1))
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (anti (Nat.le_succ (i+1))),
    Int.natCast_sub (anti (Nat.le_succ i)),show ((i+2:ℕ):ℤ) = ((i+1:ℕ):ℤ)+1 by omega]
  exact h


theorem augMore88 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) (H:Head w) :
    ∃ D:Part41.Surfaces GenericField Surface,
      Part41.Losses (Part41.ranks D jetColumns24000) 765 ∧
      (∃ t, Part41.sourceMass - 14*Part41.supportSize ≤
        Part41.prefixMass (Part41.ranks D jetColumns24000) t) ∧
      (∀ k,Part41.layer D jetColumns24000 k ≤ Part41.layer (data wt hb) jetColumns24000 k) ∧
      (∀ k,∀ W∈Part41.layer D jetColumns24000 k,H.product ^ k ∣ W):=by
  let S:=T ∪ H.factors.image principal
  have hp (P:Surface) (hP:P ∈ S):P.IsPrime:=by
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).prime
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_prime (H.irr f hf)
  have test (P:Surface) (hP:P ∈ S): @Testable P (hp P hP):=by
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).smooth.testable
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_test (H.irr f hf) (H.top f hf).1 (H.top f hf).2
  let D:=native S wt hp
  have input (i:ℕ) (W:Jets) (hW:W ∈ Part21.U w i) :
      W.support ⊆ jetColumns24000 ∧ Part41.OnAll D (i-14) W:=by
    refine ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
    intro P hP
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · have hm:= (sym_iff (P:=P) (f:=W) (r:=i-3)).mpr
        ((hb P ht).retains.span (hb P ht).prime i hW)
      exact Ideal.pow_le_pow_right (by omega:i-14 ≤ i-3) hm
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    have hdiv:f ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hf
    exact (mem_maxPow_span_irred_iff (H.irr f hf) (i-14) W).mpr
      ((pow_dvd_pow_of_dvd hdiv _).trans (H.early.span i hW))
  have hs:=Part41.supply_from_rows D columns_card (Part21.U w) 14 input
    ⟨Part21.layers,source_mass w⟩

  refine ⟨D,mixedWide88 (wt:=wt) S hp test,hs,?_,?_⟩
  · intro k W hW
    obtain ⟨h0,h1⟩:=(Part41.mem_layer D).mp hW
    exact (Part41.mem_layer _).mpr ⟨h0,fun P hp0 => h1 P (mem_union_left _ hp0)⟩
  · intro k W hW
    have hw:=((Part41.mem_layer D).mp hW).2
    refine prod_power_dvd H.factors H.rel ?_
    intro f hf
    have hP:principal f ∈ S:=mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
    letI: (principal f).IsPrime:=hp _ hP
    exact principal_extract88 f (H.irr f hf) k W (hw (principal f) hP)

end
end Koala6979.Join03


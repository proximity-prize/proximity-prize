import ProximityPrize.SubmissionLower.Series86
import ProximityPrize.SubmissionLower.LowMixed6979

/-! Record the support of the simultaneous equation before removing
the early factors. An obstruction on the original layers still supplies
all of its forced copies to this quotient. -/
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
def Forced86 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) (W:Jets):Prop:=
  ∀ f:Jets, Irreducible f → 335 ≤ Part41.weight f → ∀ u:ℕ, u ≤ 386 →
    (∀ Q∈Part41.layer (data wt hb) jetColumns24000 (u+1),f∣Q) → f^(434-u) ∣ W

private theorem powers86 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P)
    {r:ℕ} (hr:434≤r) (W:Jets) (hn:W≠0)
    (hw:W∈Part41.layer (data wt hb) jetColumns24000 r) : Forced86 wt hb W:=by
  intro f hf _ u hu common
  have hd:f∣W:=common W (Part41.layer_anti _ _ (by omega:u+1≤r) hw)
  have hc:=mem_box4Submodule_iff.mp (Part41.layer_box _ columns_box r hw)
  have hp:(shape4 f).b<K1.p:=(Proof05.box_dvd hn hd).1.trans_lt
    (hc.1.trans_lt (by decide :32160<K1.p))
  exact (pow_dvd_pow f (by omega:434-u≤r+1-(u+1))).trans
    (Part41.forced_power _ columns_down columns_box hf hp common r W hw)

theorem initial86 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) :
    ∃ V:Jets,V≠0 ∧ InBox (shape4 V) Part41.bank ∧
      Part41.OnAll (data wt hb) 450 V ∧ Forced86 wt hb V:=by
  have hl:=Part41.losses_of_prime_cases (data wt hb) columns_down columns_box
    (fun P hP => (hb P hP).height) (cases_on hb) (show 450<766 by decide)
  obtain ⟨V,hV,hn⟩:=Part41.has450_86 (data wt hb) columns_card hl (retained_supply wt hb)
  exact ⟨V,hn,mem_box4Submodule_iff.mp (Part41.layer_box _ columns_box 450 hV),
    ((Part41.mem_layer _).mp hV).2,powers86 wt hb (by decide:434≤450) V hn hV⟩

private theorem principal_extract86 (f:Jets) (hf:Irreducible f)
    [(principal f).IsPrime] (r:ℕ) (W:Jets)
    (mem:MemSymbolicPower (principal f) r W):f ^ r ∣ W:=
  (mem_maxPow_span_irred_iff hf r W).mp mem

/-- Augment by the principal primes, use shift ten on the original
contact bank, and then remove the entire early power. -/
theorem divided86 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P)
    (H:Head w) (hshape:InBox ⟨1,3,1⟩ (shape4 H.product))
    (ha: ∀ P ∈ T,H.product ∉ P)
    (small:Part41.weight H.product < 335) :
    ∃ R:Jets,R ≠ 0 ∧ InBox (shape4 R) (Part41.residual (shape4 H.product) 434) ∧
      Part41.OnAll (data wt hb) 434 R ∧ Forced86 wt hb R:=by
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
  have hpw:=Part41.simultaneous_positive (Part41.ranks_anti D jetColumns24000)
    ((Part41.ranks_zero D jetColumns24000).trans columns_card)
    (Or.inr ⟨rfl,rfl⟩) (mixed_losses (wt:=wt) S hp test) hs
  have hex : ∃ W∈Part41.layer D jetColumns24000 434,W≠0:=by
    by_contra! h
    have hbot:Part41.layer D jetColumns24000 434=⊥:=eq_bot_iff.mpr h
    rw [Part41.ranks,hbot,finrank_bot] at hpw
    omega
  obtain ⟨W,hW,hn⟩:=hex
  obtain ⟨hsupp,hw⟩:=(Part41.mem_layer D).mp hW
  have hbox:InBox (shape4 W) Part41.bank:=
    mem_box4Submodule_iff.mp (Part41.layer_box D columns_box 434 hW)
  have hd:H.product ^ 434 ∣ W:=by
    refine prod_power_dvd H.factors H.rel ?_
    intro f hf
    have hP:principal f ∈ S:=mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
    letI: (principal f).IsPrime:=hp _ hP
    exact principal_extract86 f (H.irr f hf) 434 W (hw (principal f) hP)
  have hkeep:Part41.OnAll (data wt hb) 434 W:=
    fun P hP => hw P (mem_union_left _ hP)
  obtain ⟨R,G,heq,hr,hrb,hro,hg,hgb,hgi⟩:=
    Part41.divided_equation_and_block (data wt hb) (fun P hP => (hb P hP).height)
      hn hbox hkeep hshape hd ha
  have hw':W∈Part41.layer (data wt hb) jetColumns24000 434:=
    (Part41.mem_layer _).mpr ⟨hsupp,hkeep⟩
  refine ⟨R,hr,hrb,hro,?_⟩
  intro f hf hbig u hu common
  have hrel:IsRelPrime f H.product:=by
    refine hf.isRelPrime_iff_not_dvd.mpr fun dvd => ?_
    have hfit:=Proof05.box_dvd H.ne dvd
    unfold Part41.weight at hbig small
    unfold InBox at hfit
    omega
  have hdiv:=powers86 wt hb (by decide:434≤434) W hn hw' f hf hbig u hu common
  rw [heq] at hdiv
  exact hrel.pow.dvd_of_dvd_mul_left hdiv

end
end Koala6979.Join03

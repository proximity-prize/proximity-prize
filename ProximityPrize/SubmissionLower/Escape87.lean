import ProximityPrize.SubmissionLower.Proof05
import ProximityPrize.SubmissionLower.LowMixed6979

/-! An early principal factor has to divide every member of an augmented
layer to the order of the layer. Count it together with any alleged large
common factor. This raises the escape order even after paying for the
eleven additional delayed layers in the mixed-height argument. -/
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


open Part41
variable {T:Finset Surface}
private theorem mixbad87 {n:ℕ → ℕ} (hn:Antitone n) (h0:n 0=supportSize)
    (hl:Losses n 413) (hs:∃ t,sourceMass - 14*supportSize ≤ prefixMass n t)
    (hvol:∀ i≥360,quarticDen * n i ≤ 84 * tailCoord 337 263 i ^ 4):False:=by
  obtain ⟨t,ht⟩:=hs
  have hm:Monotone (prefixMass n):=fun _ _ hle=>sum_le_sum_of_subset (range_mono hle)
  have tail:= (ht.trans (hm (Nat.le_add_left t 360))).trans
    (quartic_tail (show 0<337 by decide) (show 263 ≤ 360 by decide) hvol t)
  have hpre:=prefix_bound hn (k:=360) (fun i hi=>hl i (by omega))
  rw [h0] at hpre
  have hcap:n 360 ≤ quartic 337 263 360:=by
    apply (Nat.le_div_iff_mul_le (show 0 < quarticDen by decide)).mpr
    rw [mul_comm]
    exact hvol 360 le_rfl
  have hc:=Nat.mul_le_mul_left (360+2) hcap
  have comp:3*360*supportSize + (360+2)*quartic 337 263 360 + 3*tailBound 337 263 360 <
      3*(sourceMass - 14*supportSize) + (360+2)*supportSize:=by decide
  omega


private theorem power87 {f:Jets} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

private theorem principal_extract87 (f:Jets) (hf:Irreducible f)
    [(principal f).IsPrime] (r:ℕ) (W:Jets)
    (mem:MemSymbolicPower (principal f) r W):f ^ r ∣ W:=
  (mem_maxPow_span_irred_iff hf r W).mp mem

theorem escape87 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P)
    (H:Head w) (hsize:41 ≤ weight H.product) (hmax:weight H.product ≤ 74)
    (f:Jets) (hf:Irreducible f) (hpf:f.totalDegree < K1.p) (hbig:300 ≤ weight f) :
    ∃ W∈layer (data wt hb) jetColumns24000 300,¬ f ∣ W:=by
  by_contra! h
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
  have rel:IsRelPrime f H.product:=by
    refine hf.isRelPrime_iff_not_dvd.mpr fun hd => ?_
    have hfit:=Proof05.box_dvd H.ne hd
    unfold weight at hbig hmax
    unfold InBox at hfit
    omega
  have hcom:∀ W∈layer D jetColumns24000 300,f ∣ W:=by
    intro W hW
    obtain ⟨supp,mem⟩:=(mem_layer D).mp hW
    exact h W ((mem_layer _).mpr ⟨supp,fun P hP => mem P (mem_union_left _ hP)⟩)
  apply mixbad87 (ranks_anti D jetColumns24000) ((ranks_zero D jetColumns24000).trans columns_card)
    (mixed_losses (wt:=wt) S hp test) hs
  intro i hi
  let d:=i+1-300
  have hd:∀ W∈layer D jetColumns24000 i,(f^d * H.product^i)^1 ∣ W:=by
    intro W hW
    rw [pow_one]
    refine rel.pow.mul_dvd (forced_power D columns_down columns_box hf hpf hcom i W hW) ?_
    refine prod_power_dvd H.factors H.rel ?_
    intro g hg
    have hg':principal g ∈ S:=mem_union_right _ (mem_image.mpr ⟨g,hg,rfl⟩)
    letI : (principal g).IsPrime:=hp _ hg'
    exact principal_extract87 g (H.irr g hg) i W (((mem_layer D).mp hW).2 _ hg')
  have hf':=pow_ne_zero d hf.ne_zero
  have hH':=pow_ne_zero i H.ne
  have hw:(i+1-263)*337 ≤ weight (f^d * H.product^i):=by
    have hf'' := Nat.mul_le_mul_left d hbig
    have hH'' := Nat.mul_le_mul_left i hsize
    unfold weight at hf'' hH'' ⊢
    rw [Nat.mul_add, mul_left_comm d 5] at hf''
    rw [Nat.mul_add, mul_left_comm i 5] at hH''
    have hpw:=shape4_mul_eq hf' hH'
    have hpf':=power87 hf.ne_zero d
    have hpH:=power87 H.ne i
    unfold d at *
    omega
  have hv:=volume_after_division (box_volume GenericField)
    (layer_box D columns_box i) (mul_ne_zero hf' hH') hw hd
  rw [one_mul] at hv
  exact hv

end
end Koala6979.Join03

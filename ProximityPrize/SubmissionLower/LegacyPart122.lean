import ProximityPrize.SubmissionLower.LegacyPart115
import ProximityPrize.SubmissionLower.LegacyPart071
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Polynomial.ClassicalWronskian
set_option linter.all false

set_option Elab.async false

section GroupLegacyPart116
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
namespace Koala73.Protocol
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section
abbrev A : ℕ := 176547
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
end
end Koala73.Protocol
end
/- Adapted from the local Slices83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Protocol
noncomputable section
open scoped Classical
abbrev Decoders := K → Polynomial K
def err (u : Words) (f : Decoders) (a : K) (i : I) : K :=
  eval (P1.node i) (f a) - (u 0 i + a * u 1 i)
def zeros (u : Words) (f : Decoders) (a : K) : Finset I :=
  Finset.univ.filter fun i => err u f a i = 0
def common (u : Words) (f : Decoders) (s : Finset K) : Finset I :=
  Finset.univ.filter fun i => ∀ a ∈ s, err u f a i = 0
structure Family (u : Words) (f : Decoders) (s : Finset K) : Prop where
  deg : ∀ a ∈ s, (f a).degree < (P1.k : WithBot ℕ)
  mass : ∀ a ∈ s, A ≤ (zeros u f a).card
  bad : ∀ a ∈ s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
                      ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable {u : Words} {f : Decoders} {s t : Finset K}
theorem Family.sub (h : Family u f s) (ht : t ⊆ s) : Family u f t :=
  ⟨fun a ha => h.deg a (ht ha), fun a ha => h.mass a (ht ha), fun a ha => h.bad a (ht ha)⟩
theorem pair_extension (h : Family u f s) {a b : K} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) :
    ∃ U V : Polynomial K, U.degree < (P1.k : WithBot ℕ) ∧ V.degree < (P1.k : WithBot ℕ) ∧
      ∀ i, err u f a i = 0 → err u f b i = 0 →
        eval (P1.node i) U = u 0 i ∧ eval (P1.node i) V = u 1 i := by
  let V := (a-b)⁻¹ • (f a - f b)
  let U := f a - a • V
  have hv : V.degree < (P1.k : WithBot ℕ) :=
    (degree_smul_le _ _).trans_lt ((degree_sub_le _ _).trans_lt (max_lt (h.deg a ha) (h.deg b hb)))
  have hu : U.degree < (P1.k : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt (h.deg a ha) ((degree_smul_le _ _).trans_lt hv))
  refine ⟨U,V,hu,hv,?_⟩
  intro i hi hj
  have ea := sub_eq_zero.mp hi
  have eb := sub_eq_zero.mp hj
  have hv' : eval (P1.node i) V = u 1 i := by
    simp only [V, eval_smul, eval_sub, smul_eq_mul, ea, eb]
    rw [show u 0 i + a * u 1 i - (u 0 i + b * u 1 i) = (a-b) * u 1 i by ring,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
  refine ⟨?_,hv'⟩
  simp only [U, eval_sub, eval_smul, smul_eq_mul, hv', ea, add_sub_cancel_right]
theorem private_hit (h : Family u f s) {a b : K} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) : ∃ i ∈ zeros u f a, i ∉ zeros u f b := by
  by_contra! hall
  obtain ⟨U,V,hu,hv,he⟩ := pair_extension h ha hb hne
  have both (i : I) (hi : i ∈ zeros u f a) :=
    he i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (hall i hi)).2
  exact h.bad a ha ⟨⟨U,hu,fun i hi => (both i hi).1⟩,⟨V,hv,fun i hi => (both i hi).2⟩⟩
theorem two_hits_force_all (h : Family u f s)
    (hk : P1.k ≤ (common u f s).card)
    {a b : K} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    {i : I} (hi : i ∈ zeros u f a) (hj : i ∈ zeros u f b) :
    i ∈ common u f s := by
  obtain ⟨U,V,hu,hv,he⟩ := pair_extension h ha hb hne
  have hpk : (P1.k : WithBot ℕ) ≤ ↑(common u f s).card := by exact_mod_cast hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro c hc
  have heq : f c = U + c • V := by
    apply eq_of_degrees_lt_of_eval_index_eq (common u f s) P1.node.injective.injOn
    · exact (h.deg _ hc).trans_le hpk
    · exact ((degree_add_le _ _).trans_lt (max_lt hu ((degree_smul_le _ _).trans_lt hv))).trans_le hpk
    · intro j hj'
      have hall := (Finset.mem_filter.mp hj').2
      obtain ⟨evU,evV⟩ := he j (hall a ha) (hall b hb)
      rw [eval_add, eval_smul, evU, evV, smul_eq_mul]
      exact sub_eq_zero.mp (hall c hc)
  obtain ⟨evU,evV⟩ := he i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  unfold err
  rw [heq, eval_add, eval_smul, evU, evV, smul_eq_mul, sub_self]
theorem common_bound (h : Family u f s) (hk : P1.k ≤ (common u f s).card) :
    s.card ≤ 85598 := by
  rcases s.eq_empty_or_nonempty with he | ⟨b,hb⟩
  · simp [he]
  have hbound : (s.erase b).card ≤ (Finset.univ \ zeros u f b).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun a i => i ∈ zeros u f a)
    · intro a ha
      obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨i,hi,hj⟩ := private_hit h ha hb hne
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩, hi⟩
    · intro i hi x hx y hy
      by_contra ne
      have hc := two_hits_force_all h hk (Finset.mem_of_mem_erase hx.1)
        (Finset.mem_of_mem_erase hy.1) ne hx.2 hy.2
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2 b hb⟩)
  rw [Finset.card_erase_of_mem hb, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, IRSProfile.card_index] at hbound
  have hm : 176547 ≤ (zeros u f b).card := h.mass b hb
  omega
end
end Koala73.Slices
end
/- Adapted from the local Incidence83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
def slice (u : Words) (f : Decoders) (s : Finset K) (i : I) : Finset K :=
  s.filter fun a => err u f a i = 0
private theorem cut_arith {x y b : ℕ} (hc : y ≤ 131071)
    (hsum : x * 176547 ≤ y * x + (262144 - y) * b) :
    x * 45476 ≤ 131073 * b := by
  rcases le_total x b with he | he
  · rw [Nat.mul_comm x]
    exact Nat.mul_le_mul (by decide) he
  have hh := Nat.mul_le_mul_right (x - b) hc
  have hy := Nat.mul_le_mul_left y he
  have hb := Nat.mul_le_mul_right b (hc.trans (show 131071 ≤ 262144 by decide))
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
  have h1 : y * x + 131071 * b ≤ 131071 * x + y * b := by
    have h2 := Nat.add_le_add hh (le_refl (y*b + 131071*b))
    rw [← Nat.add_assoc, Nat.sub_add_cancel hy, Nat.add_comm (y*b),
      ← Nat.add_assoc, Nat.sub_add_cancel (Nat.mul_le_mul_left 131071 he)] at h2
    exact h2
  have h2 := Nat.add_le_add_right hsum (y*b + 131071*b)
  rw [Nat.sub_mul, Nat.add_assoc (y*x), ← Nat.add_assoc (262144*b-y*b),
    Nat.sub_add_cancel hb] at h2
  have h3 := Nat.add_le_add_right h1 (262144*b)
  have h4 : 45476 * x + (131071*x + (y*b + 131071*b)) ≤
      131073 * b + (131071*x + (y*b + 131071*b)) := by
    calc
      _ = x * 176547 + (y*b + 131071*b) := by ring
      _ ≤ _ := h2
      _ = y * x + 131071 * b + 262144 * b := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  rw [Nat.mul_comm x]
  exact Nat.le_of_add_le_add_right h4
theorem count_outside (h : Family u f s) {c : Finset I} (hk : c.card < P1.k)
    {b : ℕ} (hcut : ∀ i ∉ c, (slice u f s i).card ≤ b) :
    s.card * 45476 ≤ 131073 * b := by
  have hc : c.card ≤ 131071 := Nat.le_of_lt_succ hk
  have hsum : s.card * 176547 ≤ c.card * s.card + (262144 - c.card) * b := by
    calc
      s.card * 176547 = ∑ _a ∈ s, 176547 := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ a ∈ s, (zeros u f a).card := Finset.sum_le_sum h.mass
      _ = ∑ i : I, (slice u f s i).card := by
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun a i => err u f a i = 0)
      _ = (∑ i ∈ c, (slice u f s i).card) +
          ∑ i ∈ Finset.univ \ c, (slice u f s i).card :=
          (Finset.sum_add_sum_compl c (fun i => (slice u f s i).card)).symm
      _ ≤ (∑ _i ∈ c, s.card) + ∑ _i ∈ Finset.univ \ c, b :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _)
          (Finset.sum_le_sum fun i hi => hcut i (Finset.mem_sdiff.mp hi).2)
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index]
  exact cut_arith hc hsum
theorem count_from_slices (h : Family u f s) (hk : (common u f s).card < P1.k)
    {b : ℕ} (hcut : ∀ i ∉ common u f s, (slice u f s i).card ≤ b) :
    s.card * 45476 ≤ 131073 * b := by
  exact count_outside h hk hcut
def cost : ℕ → ℕ
  | 0 => 85598
  | d + 1 => 131073 * cost d / 45476
theorem cost_ge (d : ℕ) : 85598 ≤ cost d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [cost, Nat.le_div_iff_mul_le (by decide)]
    omega
abbrev Space := Submodule K (I → K)
def Within (u : Words) (f : Decoders) (s : Finset K) (W : Space) : Prop :=
  ∀ a ∈ s, err u f a ∈ W
theorem cut_rank {W : Space} (hw : Within u f s W)
    {i : I} (hi : i ∉ common u f s) :
    ∃ V : Space, Module.finrank K V < Module.finrank K W ∧ Within u f (slice u f s i) V := by
  let P : (I → K) →ₗ[K] K := LinearMap.proj i
  refine ⟨W ⊓ LinearMap.ker P, Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge inf_le_left ?_), ?_⟩
  · intro h
    apply hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a ha => ?_⟩
    exact LinearMap.mem_ker.mp ((show W ⊓ LinearMap.ker P ≤ LinearMap.ker P from inf_le_right)
      (h (hw a ha)))
  · intro a ha
    obtain ⟨hs, hz⟩ := Finset.mem_filter.mp ha
    exact ⟨hw a hs, LinearMap.mem_ker.mpr hz⟩
theorem dim_one (h : Family u f s) {W : Space} (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 1) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hne
  obtain ⟨i, hi, hj⟩ := private_hit h ha hb hne
  obtain ⟨j, hj', hi'⟩ := private_hit h hb ha (Ne.symm hne)
  have hnc : i ∉ common u f s := fun hc =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2 b hb⟩)
  obtain ⟨V, hv, hV⟩ := cut_rank hw hnc
  have hm := hV a (Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hi).2⟩)
  have hvz : Module.finrank K V = 0 := by omega
  have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hvz
  rw [hbot, Submodule.mem_bot] at hm
  exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hm j⟩)
theorem rank_bound (h : Family u f s) (d : ℕ) {W : Space} (hw : Within u f s W)
    (hd : Module.finrank K W ≤ d + 2) : s.card ≤ cost d := by
  induction d generalizing s W with
  | zero =>
    by_cases hk : P1.k ≤ (common u f s).card
    · exact common_bound h hk
    have hp := count_from_slices h (lt_of_not_ge hk) (b := 1) (by
      intro i hi
      obtain ⟨V,hv,hw'⟩ := cut_rank hw hi
      exact dim_one (h.sub (Finset.filter_subset _ _)) hw' (by omega))
    rw [cost]
    omega
  | succ d ih =>
    by_cases hk : P1.k ≤ (common u f s).card
    · exact (common_bound h hk).trans (cost_ge _)
    rw [cost, Nat.le_div_iff_mul_le (by decide)]
    refine count_from_slices h (lt_of_not_ge hk) ?_
    intro i hi
    obtain ⟨V,hv,hw'⟩ := cut_rank hw hi
    exact ih (h.sub (Finset.filter_subset _ _)) hw' (by omega)
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol
noncomputable section
open scoped Classical
open Finset
variable {u : Words} {f : Decoders} {s : Finset K}
def triple (u : Words) (f : Decoders) (R : Finset I) (a b c : K) : Finset I :=
  R.filter fun i => err u f a i = 0 ∧ err u f b i = 0 ∧ err u f c i = 0
theorem triple_line (h : Family u f s) {B : Finset I}
    (hB : B ⊆ common u f s) (hn : B.card = 0)
    {a b : K} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    (s.filter fun c => 131072 ≤ (triple u f (univ \ B) a b c).card).card ≤ 85598 := by
  let T := fun c => triple u f (univ \ B) a b c
  let L := s.filter fun c => 131072 ≤ (T c).card
  let D := zeros u f a ∩ zeros u f b
  have hk (c : K) (hc : c ∈ L) : P1.k ≤ (B ∪ T c).card := by
    have hd : Disjoint B (T c) :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_filter.mp hj).1).2 hi
    have htc : 131072 ≤ (T c).card := (mem_filter.mp hc).2
    rw [card_union_of_disjoint hd, hn]
    rw [zero_add]; exact htc
  have hinc (c : K) (hc : c ∈ L) :
      B ∪ T c ⊆ common u f ({a,b,c} : Finset K) := by
    intro i hi
    have he : err u f a i = 0 ∧ err u f b i = 0 ∧ err u f c i = 0 := by
      rcases mem_union.mp hi with hi | hi
      · have hl := (mem_filter.mp (hB hi)).2
        exact ⟨hl a ha,hl b hb,hl c (mem_filter.mp hc).1⟩
      · exact (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  have hcom : D ⊆ common u f L := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro c hc
    have hc' : c ∈ s := (mem_filter.mp hc).1
    have h3 : Family u f ({a,b,c} : Finset K) :=
      h.sub (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb,hc'⟩)
    have hhit := two_hits_force_all h3 ((hk c hc).trans (card_le_card (hinc c hc)))
      (by simp : a ∈ ({a,b,c} : Finset K)) (by simp : b ∈ ({a,b,c} : Finset K))
      hne (mem_inter.mp hi).1 (mem_inter.mp hi).2
    exact (mem_filter.mp hhit).2 c (by simp)
  change L.card ≤ _
  rcases L.eq_empty_or_nonempty with he|⟨c,hc⟩
  · simp [he]
  apply common_bound (h.sub (filter_subset _ _))
  apply (hk c hc).trans
  apply card_le_card
  intro i hi
  have hit := (mem_filter.mp (hinc c hc hi)).2
  exact hcom (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit a (by simp)⟩,
    mem_filter.mpr ⟨mem_univ _, hit b (by simp)⟩⟩)
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices
open Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
  {α : Type*} {T : Finset α} {l : α → K}
def holes (u : Words) (f : Decoders) (J : Finset I) (a : K) :=
  J.filter fun i => err u f a i ≠ 0
def weights (u : Words) (f : Decoders) (T : Finset α) (l : α → K) (i : I) :=
  (T.filter fun x => err u f (l x) i = 0).card
end Koala73.Slices
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices
open Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
  {α : Type*} {T : Finset α} {l : α → K}
theorem atom_group {U : Finset α} (hs : U ⊆ T) (V : Finset K)
    (hv : ∀ x ∈ U, l x ∈ V)
    (ha : ∀ z, (T.filter fun x => l x = z).card * 128400 ≤ T.card) :
    U.card * 128400 ≤ V.card * T.card := by
  rw [card_eq_sum_card_fiberwise (f := l) (t := V) hv,sum_mul]
  refine (sum_le_sum fun z _ => (Nat.mul_le_mul_right 128400 (card_le_card
      (filter_subset_filter (fun x => l x = z) hs))).trans (ha z)).trans ?_
  rw [sum_const,smul_eq_mul]
theorem holes_triple (J : Finset I) (a b c : K)
    (ht : (triple u f (univ \ (∅ : Finset I)) a b c).card < 131072) :
    J.card ≤ 131071 + (holes u f J a).card + (holes u f J b).card + (holes u f J c).card := by
  let L := holes u f J a ∪ holes u f J b ∪ holes u f J c
  have hl : L.card ≤ (holes u f J a).card + (holes u f J b).card + (holes u f J c).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hsub : J \ L ⊆ triple u f (univ \ (∅ : Finset I)) a b c := by
    intro i hi
    obtain ⟨hJ,hn⟩ := mem_sdiff.mp hi
    simp [L,holes,hJ] at hn
    exact mem_filter.mpr ⟨by simp,hn⟩
  have hu := card_le_card_sdiff_add_card (s := J) (t := L)
  have := card_le_card hsub
  omega
theorem holes_average (h : Family u f s) (ht : T.Nonempty) (hl : ∀ x ∈ T, l x ∈ s)
    (ha : ∀ z, (T.filter fun x => l x = z).card * 128400 ≤ T.card) (J : Finset I) :
    128399 * ((J.card - 131071) * T.card) ≤
      385200 * ∑ x ∈ T, (holes u f J (l x)).card := by
  let H := fun z => (holes u f J z).card
  have hpos := card_pos.mpr ht
  have hj := atom_group (l := l) (Subset.refl T) s hl ha
  have hmany : 128400 ≤ s.card := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm];exact hj) hpos
  obtain ⟨a,ha₀,hbest⟩ := s.exists_min_image H (card_pos.mp (by omega))
  obtain ⟨b,hb,hsecond⟩ := (s.erase a).exists_min_image H
    (card_pos.mp (by rw [card_erase_of_mem ha₀]; omega))
  obtain ⟨hne,hb₀⟩ := mem_erase.mp hb
  let L := s.filter fun c => 131072 ≤ (triple u f (univ \ (∅ : Finset I)) a b c).card
  have he : L.card ≤ 85598 := triple_line h (empty_subset _) rfl ha₀ hb₀ hne.symm
  let B := T.filter fun x => l x ∈ L
  have hB : B.card * 128400 ≤ 85598 * T.card :=
    (atom_group (filter_subset _ _) L (fun x hx => (mem_filter.mp hx).2) ha).trans
      (Nat.mul_le_mul_right _ he)
  let C := T.filter fun x => l x = a
  have hC : C.card * 128400 ≤ T.card := ha a
  let m := H b
  let e := J.card - 131071 - 3*m
  have hp (x : α) (hx : x ∈ T) :
      (if x ∈ T \ C then m else 0) + (if x ∈ T \ B then e else 0) ≤ H (l x) := by
    have hb' : x ∈ T \ C → m ≤ H (l x) := by
      intro hxx
      exact hsecond _ (mem_erase.mpr
        ⟨fun hxa => (mem_sdiff.mp hxx).2 (mem_filter.mpr ⟨hx,hxa⟩),hl x hx⟩)
    have hx' : x ∈ T \ B → m + e ≤ H (l x) ∨ e = 0 := by
      intro hxx
      have hq := holes_triple (u := u) (f := f) J a b (l x)
        (not_le.mp fun hxo => (mem_sdiff.mp hxx).2
          (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hl x hx,hxo⟩⟩))
      change J.card ≤ 131071 + H a + m + H (l x) at hq
      have hbe : H a ≤ m := hbest b hb₀
      dsimp only [e]
      omega
    split_ifs with h₁ h₂ h₃
    · have := hb' h₁
      rcases hx' h₂ with he|he <;> omega
    · have := hb' h₁
      omega
    · rcases hx' h₃ with he|he <;> omega
    · omega
  have hs := sum_le_sum hp
  rw [sum_add_distrib,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset,
    inter_eq_right.mpr sdiff_subset,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  have hmb : 128399 * T.card ≤ 385200 * (T \ B).card := by
    have := card_sdiff_add_card_eq_card (show B ⊆ T from filter_subset _ _)
    omega
  have hmc : 128399 * T.card ≤ 128400 * (T \ C).card := by
    have := card_sdiff_add_card_eq_card (show C ⊆ T from filter_subset _ _)
    omega
  have hp' := Nat.mul_le_mul_right e hmb
  have hq' := Nat.mul_le_mul_right m hmc
  have hr := Nat.mul_le_mul_right (128399 * T.card)
      (show J.card - 131071 ≤ 3*m + e by dsimp [e];omega)
  change _ ≤ 385200 * ∑ x ∈ T, H (l x)
  nlinarith only [hr,hp',hq',hs]
end Koala73.Slices
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices
open Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
  {α : Type*} {T : Finset α} {l : α → K}
theorem holes_weight (T : Finset α) (l : α → K) (J : Finset I) :
    (∑ x ∈ T, (holes u f J (l x)).card) + (∑ i ∈ J, weights u f T l i) = J.card*T.card := by
  have he : (∑ x ∈ T, (holes u f J (l x)).card) =
      ∑ i ∈ J, (T.filter fun x => err u f (l x) i ≠ 0).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => err u f (l x) i ≠ 0)
  rw [he,←sum_add_distrib]
  exact sum_const_nat fun i _ => by
    unfold weights
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun x => err u f (l x) i = 0)
def splitSites (u : Words) (f : Decoders) (T : Finset α) (l : α → K) : Finset I :=
  univ.filter fun i => T.card < 10 * weights u f T l i ∧
    T.card < 10 * (T.filter fun x => err u f (l x) i ≠ 0).card
private theorem estimate {c s m r h j : ℕ}
    (hp : 0 < c) (hs : c * 176547 ≤ s) (hc : h ≤ j)
    (hh : 128399 * j ≤ 128399*(131071*c) + 385200 * (j-h))
    (hl : 9*j ≤ 10*h)
    (hm : 10*s + j ≤ 10*h + 262144*c + 8*m) (he : m = r*c) :
    671 ≤ r := by
  by_contra! hr
  have : m ≤ 670*c := he.trans_le (Nat.mul_le_mul_right c (by omega))
  omega
theorem many_splits (h : Family u f s) (ht : T.Nonempty) (hl : ∀ x ∈ T, l x ∈ s)
    (ha : ∀ z, (T.filter fun x => l x = z).card * 128400 ≤ T.card) :
    671 ≤ (splitSites u f T l).card := by
  let W := weights u f T l
  let J := univ.filter fun i => 9*T.card ≤ 10*W i
  let M := splitSites u f T l
  have hs : T.card * 176547 ≤ ∑ i, W i := by
    calc
      _ = ∑ _x ∈ T, 176547 := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ x ∈ T, (zeros u f (l x)).card := sum_le_sum fun x hx => h.mass _ (hl x hx)
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => err u f (l x) i = 0)
  have hu := holes_average h ht hl ha J
  rw [Nat.sub_mul] at hu
  have hh : (∑ x ∈ T, (holes u f J (l x)).card) + (∑ i ∈ J, W i) = J.card*T.card :=
    holes_weight T l J
  have he : 9*(J.card*T.card) ≤ 10*(∑ i ∈ J, W i) := by
    rw [←Nat.mul_assoc, Nat.mul_comm 9,Nat.mul_assoc,←smul_eq_mul,←sum_const,mul_sum]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  refine estimate (r := M.card) (m := M.card*T.card) (card_pos.mpr ht) hs
    (by omega : (∑ i ∈ J, W i) ≤ J.card*T.card) (by omega) he ?_ rfl
  have hest (i : I) : 10*W i + (if i ∈ J then T.card else 0) ≤
      (if i ∈ J then 10*W i else 0) + T.card + (if i ∈ M then 8*T.card else 0) := by
    have hx : W i + (T.filter fun x => err u f (l x) i ≠ 0).card = T.card :=
      card_filter_add_card_filter_not (fun x => err u f (l x) i = 0)
    have hj : i ∈ J ↔ 9*T.card ≤ 10*W i := by simp [J]
    have hm : i ∈ M ↔ T.card < 10*W i ∧
        T.card < 10 * (T.filter fun x => err u f (l x) i ≠ 0).card := by
      simp only [M,splitSites,W,mem_filter,mem_univ,true_and]
    simp only [hj,hm]
    split_ifs <;> omega
  have hb := sum_le_sum (s := univ) (fun i _ => hest i)
  simp only [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,IRSProfile.card_index,←mul_sum] at hb
  convert hb using 1
  ring
end Koala73.Slices
end
end
/- Adapted from the local Private83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s t : Finset K} {W : Space}
theorem two_common (h : Family u f s) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 2) (hs : 4 ≤ s.card) :
    P1.k ≤ (common u f s).card := by
  by_contra! hk
  have hp := count_from_slices h hk (b := 1) (by
    intro i hi
    obtain ⟨V,hv,hw'⟩ := cut_rank hw hi
    exact dim_one (h.sub (Finset.filter_subset _ _)) hw' (by omega))
  omega
theorem private_system (h : Family u f t) (hk : P1.k ≤ (common u f t).card)
    (ht : 1 < t.card) :
    ∃ j : K → I, ∀ a ∈ t, err u f a (j a) = 0 ∧
        ∀ b ∈ t, a ≠ b → err u f b (j a) ≠ 0 := by
  have hp (a : K) (ha : a ∈ t) : ∃ i : I, err u f a i = 0 ∧
      ∀ b ∈ t, a ≠ b → err u f b i ≠ 0 := by
    obtain ⟨b,hb,hne⟩ : ∃ b ∈ t, a ≠ b := by
      obtain ⟨c,d,hc,hd,hcd⟩ := Finset.one_lt_card_iff.mp ht
      by_cases hca : a = c
      · exact ⟨d,hd,hca ▸ hcd⟩
      · exact ⟨c,hc,hca⟩
    obtain ⟨i,hi,hn⟩ := private_hit h ha hb hne
    refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
    intro c hc hne' hz
    have hcommon := two_hits_force_all h hk ha hc hne' hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcommon).2 b hb⟩)
  choose! j hj using hp
  exact ⟨j,hj⟩
theorem pair_budget (h : Family u f s) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 3) (ht : t ⊆ s) (j : K → I)
    (hj : ∀ a ∈ t, err u f a (j a) = 0 ∧ ∀ b ∈ t, a ≠ b → err u f b (j a) ≠ 0) :
    (∑ a ∈ t, (slice u f s (j a)).offDiag.card) ≤ s.card * s.card := by
  let P (a : K) := (slice u f s (j a)).offDiag
  have hdis : (t : Set K).PairwiseDisjoint P := by
    intro a ha b hb hn
    have hnc : j a ∉ common u f s :=
      fun hc => (hj a ha).2 b hb hn ((Finset.mem_filter.mp hc).2 b (ht hb))
    obtain ⟨V,hv,hV⟩ := cut_rank hw hnc
    have hnc' : j b ∉ common u f (slice u f s (j a)) :=
      fun hc => (hj b hb).2 a ha (Ne.symm hn) ((Finset.mem_filter.mp hc).2 a
        (Finset.mem_filter.mpr ⟨ht ha,(hj a ha).1⟩))
    obtain ⟨U,hu,hU⟩ := cut_rank hV hnc'
    have hs' := (h.sub (s := s) (t := slice u f s (j a)) (Finset.filter_subset _ _))
    have h1 := dim_one (hs'.sub (Finset.filter_subset _ _)) hU (by omega)
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hx',hy',_⟩ := Finset.mem_offDiag.mp hq
    exact hxy (Finset.card_le_one.mp h1 p.1
      (Finset.mem_filter.mpr ⟨hx,(Finset.mem_filter.mp hx').2⟩) p.2
      (Finset.mem_filter.mpr ⟨hy,(Finset.mem_filter.mp hy').2⟩))
  change (∑ a ∈ t, (P a).card) ≤ _
  rw [← Finset.card_biUnion hdis, ← Finset.card_product]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp ha
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hy).1⟩
private theorem lin_pair (b : Finset K) :
    b.card * 1000 ≤ b.offDiag.card + 1000000 := by
  rw [Finset.offDiag_card]
  rcases le_or_gt b.card 1000 with h | h
  · omega
  have h1 := Nat.mul_le_mul_left b.card h
  omega
theorem private_budget (h : Family u f s) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 3) (ht : t ⊆ s) (ht' : t.card ≤ 85598)
    (ht2 : 1 < t.card) (hk : P1.k ≤ (common u f t).card) :
    ∃ J : Finset I, J ⊆ Finset.univ \ common u f s ∧ J.card = t.card ∧
      (∑ i ∈ J, (slice u f s i).card) ≤ 147000000 := by
  obtain ⟨j,hj⟩ := private_system (h.sub ht) hk ht2
  have hinj : Set.InjOn j (t : Set K) := by
    intro a ha b hb he
    by_contra hn
    exact (hj a ha).2 b hb hn (he.symm ▸ (hj b hb).1)
  refine ⟨t.image j,?_,Finset.card_image_of_injOn hinj,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,c,hb,hc,hne⟩ := Finset.one_lt_card_iff.mp ht2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => ?_⟩
    have hall := (Finset.mem_filter.mp he).2
    by_cases hab : a = b
    · exact (hj a ha).2 c hc (hab ▸ hne) (hall c (ht hc))
    · exact (hj a ha).2 b hb hab (hall b (ht hb))
  · rw [Finset.sum_image hinj]
    have hs : s.card ≤ 246714 := (rank_bound h 1 hw hd).trans (by decide +kernel)
    have hh : (∑ a ∈ t, (slice u f s (j a)).card) * 1000 ≤ 246714 * 246714 + 85598 * 1000000 := by
      rw [Finset.sum_mul]
      have hp := (pair_budget h hw hd ht j hj).trans (Nat.mul_le_mul hs hs)
      have h1 := Finset.sum_le_sum (s := t) (fun a _ => lin_pair (slice u f s (j a)))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      exact h1.trans (Nat.add_le_add hp (Nat.mul_le_mul_right _ ht'))
    omega
end
end Koala73.Slices
end
end GroupLegacyPart116

section GroupLegacyPart117
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
/- Adapted from the local Rank83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K} {W : Space}
private theorem three_arith (x c m r : ℕ) (hc : c ≤ 131071) (hm : m ≤ x)
    (he : r + m + c = 262144)
    (ht : x * 176547 ≤ c * x + (r * m + 147000000)) : x ≤ 97680 := by
  have ha := Nat.mul_le_mul_right m (le_of_eq he)
  have hb := Nat.mul_le_mul_right m (ge_of_eq he)
  have hd := Nat.mul_le_mul (show c ≤ 131071 from hc) (show x-m ≤ x-m from le_rfl)
  have hcx := Nat.mul_le_mul_left c hm
  have hcx' := Nat.mul_le_mul_left 131071 hm
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hd
  have hs : 131073*m ≤ m*m + 4295032832 := by
    rcases le_or_gt m 65536 with h | h
    · have hx := Nat.mul_le_mul_left (65536-m) (show m ≤ 65537 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at hx
      have hx' := Nat.mul_le_mul_right m h
      omega
    · have hx := Nat.mul_le_mul_left (m-65536) (show 65537 ≤ m by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at hx
      have hx' := Nat.mul_le_mul_right m (show 65536 ≤ m by omega)
      omega
  rw [Nat.add_mul, Nat.add_mul] at ha hb
  omega
theorem rank_three (h : Family u f s) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 3) : s.card ≤ 97680 := by
  by_cases hk : P1.k ≤ (common u f s).card
  · exact (common_bound h hk).trans (by decide)
  have hc : (common u f s).card ≤ 131071 := Nat.le_of_lt_succ (lt_of_not_ge hk)
  let c := common u f s
  let r := Finset.univ \ c
  let n := fun i => (slice u f s i).card
  have hr : r.card + c.card = 262144 := (Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ c)).trans (Finset.card_univ.trans IRSProfile.card_index)
  have hr' : r.Nonempty := by
    apply Finset.card_pos.mp
    change c.card ≤ 131071 at hc
    omega
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image r n hr'
  obtain ⟨V, hv, hV⟩ := cut_rank hw (Finset.mem_sdiff.mp hi).2
  let t := slice u f s i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have ht' := h.sub ht
  by_cases ht4 : 4 ≤ t.card
  case neg =>
    have h3 := count_from_slices h (lt_of_not_ge hk) (b := 3) (by
      intro j hj
      exact (hmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩)).trans (Nat.le_of_lt_succ (lt_of_not_ge ht4)))
    omega
  have hk' := two_common ht' hV (by omega) ht4
  obtain ⟨J, hJ, hj, hp⟩ := private_budget h hw hd ht (common_bound ht' hk') (by omega) hk'
  have hc' : (r \ J).card + t.card + c.card = 262144 := by
    rw [← hj, Finset.card_sdiff_add_card_eq_card hJ, hr]
  refine three_arith s.card c.card t.card (r \ J).card hc (Finset.card_le_card ht) hc' ?_
  have hu : (∑ l ∈ r \ J, n l) ≤ (r \ J).card * t.card := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (r \ J) n t.card
      (fun l hl => hmax l (Finset.mem_sdiff.mp hl).1)
  have hc'' : (∑ l ∈ c, n l) ≤ c.card * s.card := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul c n s.card
      (fun l _ => Finset.card_filter_le _ _)
  calc
    s.card * 176547 = ∑ _a ∈ s, 176547 := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ a ∈ s, (zeros u f a).card := Finset.sum_le_sum h.mass
    _ = ∑ l : I, n l := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun a l => err u f a l = 0)
    _ = (∑ l ∈ c, n l) + ∑ l ∈ r, n l := (Finset.sum_add_sum_compl c n).symm
    _ = (∑ l ∈ c, n l) + ((∑ l ∈ r \ J, n l) + ∑ l ∈ J, n l) := by
      rw [Finset.sum_sdiff hJ]
    _ ≤ _ := Nat.add_le_add hc'' (Nat.add_le_add hu hp)
def refined : ℕ → ℕ
  | 0 => 97680
  | d + 1 => 131073 * refined d / 45476
theorem refined_ge (d : ℕ) : 85598 ≤ refined d := by
  induction d with
  | zero => exact (by decide)
  | succ d ih =>
    rw [refined, Nat.le_div_iff_mul_le (by decide)]
    omega
theorem refined_bound (h : Family u f s) (d : ℕ) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ d + 3) : s.card ≤ refined d := by
  induction d generalizing s W with
  | zero => exact rank_three h hw hd
  | succ d ih =>
    by_cases hk : P1.k ≤ (common u f s).card
    · exact (common_bound h hk).trans (refined_ge _)
    rw [refined, Nat.le_div_iff_mul_le (by decide)]
    refine count_from_slices h (lt_of_not_ge hk) ?_
    intro i hi
    obtain ⟨V,hv,hw'⟩ := cut_rank hw hi
    exact ih (h.sub (Finset.filter_subset _ _)) hw' (by omega)
end
end Koala73.Slices
end
/- Adapted from the local Short83 argument with revised numerical bounds. -/

section
namespace Koala73.Short
open Polynomial Finset ReedSolomon ReedSolomon.HiddenDerivative
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def Fits {K I : Type*} [Field K] (x : I → K) (d : ℕ) (S : Finset I) (w : I → K) : Prop :=
  ∃ P : Polynomial K, P.natDegree ≤ d ∧ ∀ i ∈ S, P.eval (x i) = w i
theorem padded_at_least {L ι : Type*} [Field L] [Fintype ι] {N D A m B H : ℕ}
    (cert : IsJohnsonWeightedCertificate N D A m B H)
    (hD : 1 ≤ D) (hDA : D+1 ≤ A) (_hAn : A ≤ N) (hB : B ≤ 2*D+1)
    (x : ι ↪ L) (u v : ι → L) (T : Finset L) (S : L → Finset ι) (g : L → L[X])
    (active : Finset ι) (small : active.card ≤ N) (room : N ≤ Fintype.card ι)
    (sub : ∀ z ∈ T, S z ⊆ active) (size : ∀ z ∈ T, A ≤ (S z).card)
    (dg : ∀ z ∈ T, (g z).natDegree ≤ D)
    (hit : ∀ z ∈ T, ∀ i ∈ S z, (g z).eval (x i) = u i+z*v i)
    (bad : ∀ z ∈ T, ¬Fits x D (S z) v) :
    (T.card : ℚ) ≤ johnsonWeightedRefinedExceptionCount N D A B H := by
  classical
  obtain ⟨U,includeU,_,length⟩ := exists_subsuperset_card_eq (subset_univ active) small
    (room.trans_eq (card_univ (α := ι)).symm)
  let enum : Fin N ≃ U := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using length)).symm
  let idx : Fin N ↪ ι := enum.toEmbedding.trans (Function.Embedding.subtype _)
  let y := idx.trans x
  let f := u ∘ idx
  let h := v ∘ idx
  obtain ⟨ex,nex,explain⟩ := exists_weightedJohnson_line_exactCorrelatedPair y f h cert hD hDA hB
  apply le_trans _ nex
  exact_mod_cast (show T.card ≤ ex.card from card_le_card (by
    intro z hz
    by_contra outside
    let lift (i : ι) (hi : i ∈ S z) : Fin N := enum.symm ⟨i,includeU (sub z hz hi)⟩
    have cancel (i : ι) (hi : i ∈ S z) : idx (lift i hi) = i := by
      change (enum (enum.symm _)).val = i
      rw [Equiv.apply_symm_apply]
    let points := polynomialAgreementSet y (fun i => f i+z*h i) (g z)
    have agree (i : ι) (hi : i ∈ S z) : lift i hi ∈ points := by
      apply (mem_polynomialAgreementSet _ _ _ _).2
      change (g z).eval (x (idx (lift i hi))) = u (idx (lift i hi))+z*v (idx (lift i hi))
      rw [cancel i hi]; exact hit z hz i hi
    have cover : S z ⊆ points.image idx := by
      intro i hi
      exact mem_image.mpr ⟨lift i hi,agree i hi,cancel i hi⟩
    have many : A ≤ points.card := by
      exact (size z hz).trans ((card_le_card cover).trans card_image_le)
    have degree : (g z).degree < D+1 := (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le (dg z hz))))
    obtain ⟨pair,_,dv,_,sets⟩ := explain z outside (g z) degree many
    apply bad z hz
    refine ⟨pair.2,?_,?_⟩
    · by_cases zero : pair.2 = 0
      · simp [zero]
      · have bound := (natDegree_lt_iff_degree_lt zero).2 dv
        omega
    · intro i hi
      have node := agree i hi
      change lift i hi ∈ polynomialAgreementSet (y.trans ⟨RingHom.id L,(RingHom.id L).injective⟩)
        (fun t => (RingHom.id L) (f t) + z*(RingHom.id L) (h t)) (g z) at node
      rw [sets] at node
      have direction := ((mem_commonPolynomialAgreementSet _ _ _ _ _ _).1 node).2
      change pair.2.eval (x (idx (lift i hi))) = v (idx (lift i hi)) at direction
      simpa only [cancel] using direction))
theorem quotient_identity {L I : Type*} [Field L] (x : I ↪ L) (B : Finset I)
    (P : L[X]) (vanish : ∀ i ∈ B, P.eval (x i)=0) :
    Lagrange.nodal B x * (P /ₘ Lagrange.nodal B x)=P := by
  classical
  let H := Lagrange.nodal B x
  have id := modByMonic_add_div P H
  suffices zero : P %ₘ H=0 by simpa [zero] using id
  by_contra ne
  have low := degree_modByMonic_lt P (Lagrange.nodal_monic (s:=B) (v:=x))
  change (P %ₘ H).degree < _ at low
  rw [degree_eq_natDegree ne,Lagrange.degree_nodal] at low
  apply ne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (x.injective.comp (Subtype.val_injective (p:=fun i => i∈B)))
  · intro i
    have eq := congrArg (Polynomial.eval (x i.val)) id
    simpa [eval_add,eval_mul,H,Lagrange.eval_nodal_at_node i.property,vanish _ i.property] using eq
  · simpa only [Fintype.card_coe, Nat.cast_lt] using low
theorem shortenedOn {L I : Type*} [Field L] [Fintype I] (x : I ↪ L)
    (n d A b m j h : ℕ) (domain : Finset I) (length : domain.card ≤ n) (lengthBound : n ≤ Fintype.card I)
    (leD : b≤d) (leA : b≤A) (positive : 1 ≤ d-b)
    (da : d-b+1≤A-b) (an : A≤n) (jbound : j≤2*(d-b)+1)
    (cert : IsJohnsonWeightedCertificate (n-b) (d-b) (A-b) m j h)
    (u v : I → L) (T : Finset L) (S : L → Finset I) (g : L → L[X])
    (B : Finset I) (cardB : B.card=b) (hB : B ⊆ domain) (hall : ∀ z ∈ T, S z ⊆ domain)
    (common : ∀ z∈T, B ⊆ S z) (size : ∀ z∈T, A≤(S z).card)
    (degree : ∀ z∈T,(g z).natDegree≤d)
    (hit : ∀ z∈T, ∀ i∈S z,(g z).eval (x i)=u i+z*v i)
    (bad : ∀ z∈T, ¬Fits x d (S z) v) :
    (T.card : ℚ) ≤ johnsonWeightedRefinedExceptionCount (n-b) (d-b) (A-b) j h := by
  classical
  let H := Lagrange.nodal B x
  let P := Lagrange.interpolate B x u
  let Q := Lagrange.interpolate B x v
  let W (z : L) := g z-(P+C z*Q)
  let Xg (z : L) := W z /ₘ H
  let U (i : I) := (u i-P.eval (x i))/H.eval (x i)
  let V (i : I) := (v i-Q.eval (x i))/H.eval (x i)
  have interp (f : I → L) (i : I) (hi : i ∈ B) := Lagrange.eval_interpolate_at_node f x.injective.injOn hi
  have dInterp (f : I → L) : (Lagrange.interpolate B x f).natDegree ≤ d := by
    have e := natDegree_le_of_degree_le (Lagrange.degree_interpolate_le f (x.injective.injOn (s:=B)))
    exact e.trans (by omega)
  have bound (z) (hz : z∈T) : (Xg z).natDegree≤d-b := by
    dsimp only [Xg,H]
    rw [natDegree_divByMonic _ (Lagrange.nodal_monic (s:=B) (v:=x)),Lagrange.natDegree_nodal,cardB]
    apply Nat.sub_le_sub_right
    exact (natDegree_sub_le _ _).trans (max_le (degree _ hz)
      ((natDegree_add_le _ _).trans (max_le (dInterp u) ((natDegree_C_mul_le _ _).trans (dInterp v)))))
  have id (z) (hz : z∈T) : H*Xg z=W z := by
    apply quotient_identity
    intro i hi
    simp only [W,P,Q,eval_sub,eval_add,eval_mul,eval_C,interp u i hi,interp v i hi,hit z hz i (common z hz hi),sub_self]
  have unit (i) (outside : i∉B) : H.eval (x i)≠0 :=
    Lagrange.eval_nodal_not_at_node (fun k hk eq => outside (x.injective eq ▸ hk))
  let R (z : L) := S z \ B
  let active : Finset I := domain \ B
  apply padded_at_least cert positive da (Nat.sub_le_sub_right an _) jbound
    x U V T R Xg active
  · unfold active
    rw [card_sdiff_of_subset hB, cardB]
    exact Nat.sub_le_sub_right length _
  · omega
  · exact fun z hz i mem => mem_sdiff.mpr ⟨hall z hz (mem_sdiff.mp mem).1,(mem_sdiff.mp mem).2⟩
  · intro z hz
    dsimp only [R]
    rw [card_sdiff_of_subset (common z hz),cardB]
    exact Nat.sub_le_sub_right (size z hz) _
  · exact bound
  · intro z hz i hi
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hi
    have eq := congrArg (Polynomial.eval (x i)) (id z hz)
    simp only [W,eval_mul,eval_sub,eval_add,eval_C,hit z hz i inside] at eq
    dsimp [U,V]
    field_simp [unit i outside]
    linear_combination eq
  · intro z hz fits
    obtain ⟨q,dq,ag⟩ := fits
    apply bad z hz
    refine ⟨Q+H*q,(natDegree_add_le _ _).trans (max_le (dInterp v) (natDegree_mul_le.trans ?_)),?_⟩
    · dsimp only [H]; rw [Lagrange.natDegree_nodal,cardB]; omega
    · intro i hi
      rw [eval_add,eval_mul]
      by_cases bin : i∈B
      · simp only [H,Q,Lagrange.eval_nodal_at_node bin,interp v i bin,zero_mul,add_zero]
      · have eq := ag i (mem_sdiff.mpr ⟨hi,bin⟩)
        change q.eval (x i)=(v i-Q.eval (x i))/H.eval (x i) at eq
        have pr := (eq_div_iff (unit i bin)).mp eq
        linear_combination pr
end
end Koala73.Short
end
/- Adapted from the local Johnson83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol Polynomial
open ReedSolomon.HiddenDerivative
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
def SharedCap (b cap : ℕ) : Prop :=
  ∀ {u : Words} {f : Decoders} {s : Finset K}, Family u f s →
    b ≤ (common u f s).card → s.card ≤ cap
def DimCap (d cap : ℕ) : Prop :=
  ∀ {u : Words} {f : Decoders} {s : Finset K} {W : Space}, Family u f s →
    Within u f s W → Module.finrank K W ≤ d → s.card ≤ cap
theorem shortened_active {N b m j H cap : ℕ}
    (hn1 : 176547 ≤ N) (hn2 : N ≤ 262144) (hb : b < 131071) (hj : j ≤ 2*(131071-b)+1)
    (cert : IsJohnsonWeightedCertificate (N-b) (131071-b) (176547-b) m j H)
    (price : johnsonWeightedRefinedExceptionCount (N-b) (131071-b) (176547-b) j H <
       ((cap+1 : ℕ) : ℚ)) (h : Family u f s) (hg : b ≤ (common u f s).card)
    (R : Finset I) (hr : R.card ≤ N) (hh : ∀ a ∈ s, zeros u f a ⊆ R) :
    s.card ≤ cap := by
  rcases s.eq_empty_or_nonempty with hem|⟨a₀,h₀⟩
  · simp [hem]
  obtain ⟨B,hB,hn⟩ := Finset.exists_subset_card_eq hg
  have he (a : K) (ha : a ∈ s) (i : I) (hi : i ∈ zeros u f a) :
      eval (P1.node i) (f a) = u 0 i + a * u 1 i := sub_eq_zero.mp (Finset.mem_filter.mp hi).2
  have hd (a : K) (ha : a ∈ s) : (f a).natDegree ≤ 131071 := by
    by_cases h0 : f a = 0
    · simp [h0]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).mpr (h.deg a ha))
  have hf (a : K) (ha : a ∈ s) : ¬Short.Fits P1.node 131071 (zeros u f a) (u 1) := by
    rintro ⟨Q,hQ,hv⟩
    have hq : Q.degree < (P1.k : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ))
    apply h.bad a ha
    refine ⟨⟨f a - a • Q, (degree_sub_le _ _).trans_lt (max_lt (h.deg a ha)
      ((degree_smul_le _ _).trans_lt hq)),?_⟩,⟨Q,hq,hv⟩⟩
    intro i hi
    rw [eval_sub, eval_smul, smul_eq_mul, he a ha i hi, hv i hi, add_sub_cancel_right]
  have hc := Short.shortenedOn P1.node N 131071 176547 b m j H R hr (hn2.trans_eq IRSProfile.card_index.symm)
    (by omega) (by omega) (by omega) (by omega) hn1 hj cert (u 0) (u 1)
    s (zeros u f) f B hn
    (fun i hi => hh a₀ h₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hB hi)).2 a₀ h₀⟩))
    hh (fun a ha i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hB hi)).2 a ha⟩)
    h.mass hd he hf
  have hl : s.card < cap + 1 := by exact_mod_cast hc.trans_lt price
  exact Nat.le_of_lt_succ hl
theorem shortened {b m j H cap : ℕ}
    (hb : b < 131071) (hj : j ≤ 2*(131071-b)+1)
    (cert : IsJohnsonWeightedCertificate (262144-b) (131071-b) (176547-b) m j H)
    (price : johnsonWeightedRefinedExceptionCount (262144-b) (131071-b) (176547-b) j H <
       ((cap+1 : ℕ) : ℚ)) : SharedCap b cap := by
  intro u f s h hg
  exact shortened_active (N := 262144) (by decide) le_rfl hb hj cert price h hg
    Finset.univ (le_of_eq (Finset.card_univ.trans IRSProfile.card_index)) (fun _ _ => Finset.subset_univ _)
private theorem charge {x c b t : ℕ} (hc : c ≤ b) (hb : b < 131071)
    (ha : t ≤ x) (hs : x * 176547 ≤ c*x + (262144-c)*t) :
    x * (176547-b) ≤ (262144-b)*t := by
  have hbc : c ≤ 262144 := by omega
  have hbt : b ≤ 262144 := by omega
  have hba : b ≤ 176547 := by omega
  zify [hbc,hbt,hba] at *
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)]
theorem step {d b c v y : ℕ} (hprev : DimCap d v) (hshort : SharedCap b c)
    (hb : b < 131071) (hc : c ≤ y) (hv : v ≤ y)
    (hpay : (262144-b)*v < (y+1)*(176547-b)) : DimCap (d+1) y := by
  intro u f s W h hw hd
  by_cases hx : s.card ≤ v
  · exact hx.trans hv
  by_cases hk : b ≤ (common u f s).card
  · exact (hshort h hk).trans hc
  let C := common u f s
  have hcut (i : I) (hi : i ∉ C) : (slice u f s i).card ≤ v := by
    obtain ⟨V,hV,hv'⟩ := cut_rank hw hi
    exact hprev (h.sub (Finset.filter_subset _ _)) hv' (by omega)
  have hsum : s.card * 176547 ≤ C.card * s.card + (262144 - C.card) * v := by
    calc
      s.card * 176547 = ∑ _a ∈ s, 176547 := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ a ∈ s, (zeros u f a).card := Finset.sum_le_sum h.mass
      _ = ∑ i : I, (slice u f s i).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a i => err u f a i = 0)
      _ = (∑ i ∈ C, (slice u f s i).card) + ∑ i ∈ Finset.univ \ C, (slice u f s i).card :=
          (Finset.sum_add_sum_compl C (fun i => (slice u f s i).card)).symm
      _ ≤ (∑ _i ∈ C, s.card) + ∑ _i ∈ Finset.univ \ C, v :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _)
          (Finset.sum_le_sum fun i hi => hcut i (Finset.mem_sdiff.mp hi).2)
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index]
  have hlt := (charge (le_of_not_ge hk) hb (le_of_not_ge hx) hsum).trans_lt hpay
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol ReedSolomon.HiddenDerivative
noncomputable section
theorem cap5 : DimCap 5 811458 := by
  intro u f s W h hw hd
  exact (refined_bound h 2 hw hd).trans (by decide +kernel)
theorem shared122750 : SharedCap 122750 2072000 := by
  apply shortened (m := 1) (j := 3) (H := 7) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared118250 : SharedCap 118250 5197064 := by
  apply shortened (m := 1) (j := 3) (H := 13) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared115000 : SharedCap 115000 11995830 := by
  apply shortened (m := 2) (j := 6) (H := 11) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared110250 : SharedCap 110250 27191036 := by
  apply shortened (m := 2) (j := 6) (H := 20) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared106000 : SharedCap 106000 61746943 := by
  apply shortened (m := 3) (j := 8) (H := 28) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared102250 : SharedCap 102250 131098563 := by
  apply shortened (m := 4) (j := 9) (H := 46) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared98750 : SharedCap 98750 283146132 := by
  apply shortened (m := 5) (j := 11) (H := 72) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared95750 : SharedCap 95750 574709265 := by
  apply shortened (m := 7) (j := 15) (H := 97) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared93250 : SharedCap 93250 1115685305 := by
  apply shortened (m := 9) (j := 19) (H := 138) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared91000 : SharedCap 91000 2206631723 := by
  apply shortened (m := 11) (j := 23) (H := 212) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared89000 : SharedCap 89000 4445352060 := by
  apply shortened (m := 14) (j := 28) (H := 333) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared87250 : SharedCap 87250 9008027807 := by
  apply shortened (m := 18) (j := 36) (H := 502) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared86000 : SharedCap 86000 16568493932 := by
  apply shortened (m := 22) (j := 43) (H := 750) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared84750 : SharedCap 84750 33564870771 := by
  apply shortened (m := 28) (j := 55) (H := 1153) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared84000 : SharedCap 84000 55601568822 := by
  apply shortened (m := 34) (j := 66) (H := 1564) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared83000 : SharedCap 83000 125282475284 := by
  apply shortened (m := 44) (j := 85) (H := 2675) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared82500 : SharedCap 82500 204996175802 := by
  apply shortened (m := 52) (j := 100) (H := 3679) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared82250 : SharedCap 82250 289523192460 := by
  apply shortened (m := 50) (j := 96) (H := 5386) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared81500 : SharedCap 81500 739883535285 := by
  apply shortened (m := 79) (j := 151) (H := 8602) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared81000 : SharedCap 81000 1822194764742 := by
  apply shortened (m := 109) (j := 207) (H := 15286) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80750 : SharedCap 80750 3222816268770 := by
  apply shortened (m := 130) (j := 247) (H := 22536) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80500 : SharedCap 80500 6476219475472 := by
  apply shortened (m := 164) (j := 311) (H := 35774) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80250 : SharedCap 80250 15967182661905 := by
  apply shortened (m := 220) (j := 416) (H := 65588) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem cap6 : DimCap 6 2102577 :=
  step cap5 shared122750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap7 : DimCap 7 5197064 :=
  step cap6 shared118250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap8 : DimCap 8 12424923 :=
  step cap7 shared115000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap9 : DimCap 9 28466917 :=
  step cap8 shared110250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap10 : DimCap 10 63006765 :=
  step cap9 shared106000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap11 : DimCap 11 135596372 :=
  step cap10 shared102250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap12 : DimCap 12 284787763 :=
  step cap11 shared98750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap13 : DimCap 13 586494239 :=
  step cap12 shared95750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap14 : DimCap 14 1189182779 :=
  step cap13 shared93250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap15 : DimCap 15 2379060604 :=
  step cap14 shared91000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap16 : DimCap 16 4705130606 :=
  step cap15 shared89000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap17 : DimCap 17 9215305242 :=
  step cap16 shared87250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap18 : DimCap 18 17926830558 :=
  step cap17 shared86000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap19 : DimCap 19 34642877000 :=
  step cap18 shared84750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap20 : DimCap 20 66684178636 :=
  step cap19 shared84000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap21 : DimCap 21 127701267785 :=
  step cap20 shared83000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap22 : DimCap 22 243928743606 :=
  step cap21 shared82500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap23 : DimCap 23 465352210592 :=
  step cap22 shared82250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap24 : DimCap 24 884437012532 :=
  step cap23 shared81500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap25 : DimCap 25 1680939321512 :=
  step cap24 shared81500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap26 : DimCap 26 3186830276784 :=
  step cap25 shared81000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap27 : DimCap 27 6034342319978 :=
  step cap26 shared80750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap28 : DimCap 28 11412142767291 :=
  step cap27 shared80500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap29 : DimCap 29 21556230168267 :=
  step cap28 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap30 : DimCap 30 40717249033996 :=
  step cap29 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap31 : DimCap 31 76910218343143 :=
  step cap30 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap32 : DimCap 32 145274590644647 :=
  step cap31 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap33 : DimCap 33 274407057236647 :=
  step cap32 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap34 : DimCap 34 518323491583358 :=
  step cap33 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap35 : DimCap 35 979053689918308 :=
  step cap34 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap36 : DimCap 36 1849320247505121 :=
  step cap35 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap37 : DimCap 37 3493154066063288 :=
  step cap36 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap38 : DimCap 38 6598167810965198 :=
  step cap37 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap39 : DimCap 39 12463183025511736 :=
  step cap38 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap40 : DimCap 40 23541524795605592 :=
  step cap39 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap41 : DimCap 41 44467243124623649 :=
  step cap40 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap42 : DimCap 42 83993527533674922 :=
  step cap41 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
end
end Koala73.Slices
end
end GroupLegacyPart117

section GroupLegacyPart118
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol ReedSolomon.HiddenDerivative
noncomputable section
open scoped Classical
def active (u : Words) (f : Decoders) (t : Finset K) : Finset I :=
  t.biUnion (zeros u f)
structure Spread (u : Words) (f : Decoders) (s : Finset K) : Prop where
  rankBound : ∀ t ⊆ s, ∀ W : Space, Within u f t W → Module.finrank K W ≤ 42 →
    t.card ≤ 83993527533674922
  coreBound : ∀ t ⊆ s, 80250 ≤ (common u f t).card → t.card ≤ 15967182661905
  at237780 : ∀ t ⊆ s, 0 ≤ (common u f t).card → (active u f t).card ≤ 237780 →
    t.card ≤ 120755205555423613
  at262144 : ∀ t ⊆ s, 79562 ≤ (common u f t).card → (active u f t).card ≤ 262144 →
    t.card ≤ 126816883145195756
  at238604 : ∀ t ⊆ s, 10000 ≤ (common u f t).card → (active u f t).card ≤ 238604 →
    t.card ≤ 9341365625884
  at241984 : ∀ t ⊆ s, 30000 ≤ (common u f t).card → (active u f t).card ≤ 241984 →
    t.card ≤ 10478670397933
  at247032 : ∀ t ⊆ s, 50000 ≤ (common u f t).card → (active u f t).card ≤ 247032 →
    t.card ≤ 12750265594399
  at252823 : ∀ t ⊆ s, 65000 ≤ (common u f t).card → (active u f t).card ≤ 252823 →
    t.card ≤ 16137856091811
  at257135 : ∀ t ⊆ s, 73000 ≤ (common u f t).card → (active u f t).card ≤ 257135 →
    t.card ≤ 19311676442571
  at259075 : ∀ t ⊆ s, 76000 ≤ (common u f t).card → (active u f t).card ≤ 259075 →
    t.card ≤ 20938029192411
  at261239 : ∀ t ⊆ s, 79000 ≤ (common u f t).card → (active u f t).card ≤ 261239 →
    t.card ≤ 22965875514215
theorem spread_of_family {u : Words} {f : Decoders} {s : Finset K} (h : Family u f s) :
    Spread u f s where
  rankBound _ ht _ hw hd := cap42 (h.sub ht) hw hd
  coreBound _ ht hc := shared80250 (h.sub ht) hc
  at237780 t ht hc ha := by
    refine shortened_active (N := 237780) (m := 4325) (j := 5825) (H := 16852439)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at262144 t ht hc ha := by
    refine shortened_active (N := 262144) (m := 4485) (j := 8444) (H := 25292003)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at238604 t ht hc ha := by
    refine shortened_active (N := 238604) (m := 185) (j := 254) (H := 32179)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at241984 t ht hc ha := by
    refine shortened_active (N := 241984) (m := 197) (j := 285) (H := 37354)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at247032 t ht hc ha := by
    refine shortened_active (N := 247032) (m := 210) (j := 327) (H := 47226)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at252823 t ht hc ha := by
    refine shortened_active (N := 252823) (m := 229) (j := 386) (H := 59164)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at257135 t ht hc ha := by
    refine shortened_active (N := 257135) (m := 241) (j := 429) (H := 69991)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at259075 t ht hc ha := by
    refine shortened_active (N := 259075) (m := 248) (j := 452) (H := 74792)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at261239 t ht hc ha := by
    refine shortened_active (N := 261239) (m := 254) (j := 475) (H := 81184)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
abbrev criticalSize : ℕ := 137490364055697544
structure Critical (u : Words) (f : Decoders) (s : Finset K) : Prop extends Family u f s where
  size_eq : s.card = criticalSize
  high_rank : ∀ W : Space, Within u f s W → 43 ≤ Module.finrank K W
  small_core : (common u f s).card < 80250
  few_shared : (common u f s).card < 79562
  many_active : 237781 ≤ (active u f s).card
  spread : Spread u f s
theorem critical_of_size {u : Words} {f : Decoders} {s : Finset K}
    (h : Family u f s) (hs : s.card = criticalSize) : Critical u f s := by
  have he := spread_of_family h
  unfold criticalSize at hs
  refine ⟨h,hs,?_,?_,?_,?_,he⟩
  · intro W hw
    by_contra! hd
    have hx := he.rankBound s (Finset.Subset.refl s) W hw (by omega)
    omega
  · by_contra! hc
    have hx := he.coreBound s (Finset.Subset.refl s) hc
    omega
  · by_contra! hc
    have hx := he.at262144 s (Finset.Subset.refl s) hc (by
      exact (Finset.card_le_univ _).trans_eq IRSProfile.card_index)
    omega
  · by_contra! hu
    have hx := he.at237780 s (Finset.Subset.refl s) (Nat.zero_le _) (by omega)
    omega
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 24000
noncomputable section
namespace Koala73.Slices
open Geometry PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {E : Type} [Field E]
abbrev Generic := AlgebraicClosure (RatFunc K)
def toGeneric : K[X] →+* Generic :=
  (algebraMap (RatFunc K) Generic).comp (algebraMap K[X] (RatFunc K))
theorem injGeneric : Function.Injective toGeneric :=
  (algebraMap (RatFunc K) Generic).injective.comp (IsFractionRing.injective _ _)
end Koala73.Slices
end
end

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
variable [Finite σ] {P : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}
omit [Finite σ] in
theorem prime_contains_factor (hp : P.IsPrime) (hf : f ≠ 0) (hm : f ∈ P) :
    ∃ h ∈ P, Prime h := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem hm hu)).elim
  | mul a i ha hi ih =>
    rcases hp.mem_or_mem hm with hi'|ha'
    · exact ⟨i,hi',hi.prime⟩
    · exact ih ha ha'
theorem top_factor (hp : P.IsPrime) (hf : f ≠ 0) (hm : f ∈ P)
    (hd : Nat.card σ - 2 < dim P) : ∃ h, Prime h ∧ ∀ g, g ∈ P ↔ h ∣ g := by
  obtain ⟨h,hh,hp'⟩ := prime_contains_factor hp hf hm
  let J := Ideal.span {h}
  have hj : J.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hJ : J ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hh
  have hd' : dim J ≤ Nat.card σ - 1 := natDegree_affineHilbertPolynomial_le_of_mem hp'.ne_zero
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  refine ⟨h,hp',fun g => ⟨fun hg => ?_,fun hg => hJ (Ideal.mem_span_singleton.mpr hg)⟩⟩
  rw [←Ideal.mem_span_singleton]
  by_contra hn
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hj (f := g) hn le_rfl).1
  have hv : dim P ≤ dim (J ⊔ Ideal.span {g}) :=
    natDegree_affineHilbertPolynomial_le_of_le (sup_le hJ ((Ideal.span_singleton_le_iff_mem _).mpr hg))
  exact hd.not_ge ((hv.trans hu).trans ((Nat.sub_le_sub_right hd' 1).trans_eq (by omega)))
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
def allowance (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => allowance B n * B (n+1)
theorem allowance_pos (B : ℕ → ℕ) (hp : ∀ i, 0 < B i) (n : ℕ) :
    0 < allowance B n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (hp _)
end Koala73.Slices
end
end
end GroupLegacyPart118

section GroupLegacyPart119
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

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
theorem partial_vars {p : R} {i j : σ} (h : j ∈ (pderiv i p).vars) : j ∈ p.vars := by
  obtain ⟨e,he,hpos⟩ := coord_term h
  have hh : e + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff,coeff_pderiv] at he
    exact mem_support_iff.mpr (left_ne_zero_of_mul he)
  have hl := le_degreeOf_of_mem_support j hh
  rw [Finsupp.add_apply] at hl
  exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Early
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
theorem fac7 {m : ℕ} (hm : m < 2130706433) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
end Koala73.Slices.Early
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
def low (s : Finset K) (g : Decoders) (H : ℕ) : Prop :=
  ∀ L : K[X] →ₗ[K] K, ∃ r : K[X], r.natDegree ≤ H ∧ ∀ z ∈ s, eval z r = L (g z)
theorem first_coeff (hg : ∃ z ∈ s, g z ≠ 0) (x : K) :
    ∃ L : K[X] →ₗ[K] K, (∃ z ∈ s, L (g z) ≠ 0) ∧
      ∀ z ∈ s, ∀ p : K[X], L (g z * p) = L (g z) * eval x p := by
  have he : ∃ j : ℕ, ∃ z ∈ s, (taylor x (g z)).coeff j ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := hg
    by_contra! ha
    apply hn
    apply taylor_injective x
    rw [map_zero]
    ext j; rw [ha j z hz,coeff_zero]
  let j := Nat.find he
  refine ⟨(lcoeff K j).comp (taylor x),Nat.find_spec he,?_⟩
  intro z hz p
  change (taylor x (g z * p)).coeff j = (taylor x (g z)).coeff j * _
  rw [taylor_mul,coeff_mul]
  rw [sum_eq_single_of_mem (j,0) (by simp)]
  · simp [taylor_coeff_zero]
  intro a ha hne
  have hs : a.1 + a.2 = j := Finset.mem_antidiagonal.mp ha
  have ha₁ : a.1 < j := by
    by_contra! hw
    exact hne (Prod.ext (by simp; omega) (by simp;omega))
  have hv : (taylor x (g z)).coeff a.1 = 0 :=
    by_contra fun hq => Nat.not_lt_of_le (Nat.find_min' he ⟨z,hz,hq⟩) ha₁
  rw [hv,zero_mul]
theorem rational_count (h : Family u f s) (hg : ∃ z ∈ s, g z ≠ 0)
    (hr : low s g H) (hp : low s (fun z => g z * f z) B) :
    s.card ≤ max 128399 (10 * max B (H+1)) := by
  by_contra! hn
  have ha : ∀ z, (s.filter fun x => id x = z).card * 128400 ≤ s.card := by
    intro z
    have hsub : s.filter (fun x => id x = z) ⊆ {z} :=
      fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hm := many_splits (l := id) h (card_pos.mp (by omega)) (fun _ h => h) ha
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 671) hm)
  obtain ⟨hh,hmiss⟩ := (mem_filter.mp hi).2
  obtain ⟨L,hgL,hL⟩ := first_coeff hg (P1.node i)
  obtain ⟨r,h₁,h₂⟩ := hr L
  obtain ⟨p,h₃,h₄⟩ := hp L
  let q : K[X] := p - r*(C (u 0 i)+Polynomial.X*C (u 1 i))
  have hd : q.natDegree ≤ max B (H+1) := by
    refine (natDegree_sub_le ..).trans (max_le_max h₃ (natDegree_mul_le.trans (Nat.add_le_add h₁ ?_)))
    exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  have he (z : K) (hz : z ∈ s) : eval z q = eval z r * err u f z i := by
    simp only [q,eval_sub,eval_add,eval_mul,eval_X,eval_C,h₂ z hz,h₄ z hz,hL z hz,err,mul_sub]
  by_cases hq : q = 0
  · have hrn : r ≠ 0 := by
      obtain ⟨z,hz,hne⟩ := hgL
      intro hro
      exact hne (by rw [← h₂ z hz,hro,eval_zero])
    have hrz : (s.filter fun x => err u f (id x) i ≠ 0).card ≤ H := by
      apply le_trans _ h₁
      apply card_le_natDegree_of_injOn_of_eval_eq_zero hrn Function.injective_id.injOn
      intro z hz
      have hp := he z (mem_filter.mp hz).1
      rw [hq,eval_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_right (mem_filter.mp hz).2
    omega
  · have hqz : weights u f s id i ≤ max B (H+1) := by
      apply le_trans _ hd
      apply card_le_natDegree_of_injOn_of_eval_eq_zero hq Function.injective_id.injOn
      intro z hz
      change eval z q = 0
      rw [he z (mem_filter.mp hz).1,show err u f z i = 0 from (mem_filter.mp hz).2,mul_zero]
    omega
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
theorem poly_bound (h : Family u f s) (z : K) (hz : z ∈ s) : (f z).natDegree ≤ 131071 := by
  by_cases hn : f z = 0
  · simp [hn]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).mpr (h.deg _ hz))
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
abbrev p : ℕ := 2130706433
open FrobeniusLocator
variable {d t k : ℕ}
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
abbrev σ := frobenius K p
abbrev primeMap (f : Decoders) : Decoders := fun z => (f z).map σ
theorem conjugate (i : I) (q : K[X]) :
    eval (P1.node i) (q.map σ) = eval (P1.node i) q ^ p :=
  Strata.eval_coefficient_map σ q _ (Native.native_domain_fixed i)
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
variable {e v : ℕ}
theorem low_eq (hf : low s f H) (he : ∀ z ∈ s, g z = f z) : low s g H := by
  intro L
  obtain ⟨r,hr,er⟩ := hf L
  exact ⟨r,hr,fun z hz => (er z hz).trans (congrArg L (he z hz).symm)⟩
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
def missed (u : Words) (f : Decoders) (z : K) :=
  univ.filter fun i => err u f z i ≠ 0
theorem few_near (h : Family u f s) (hh : ∀ z ∈ s, (missed u f z).card ≤ 43690) :
    s.card ≤ 85598 := by
  by_contra! hs
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have hv := triple_line (B:=∅) h (empty_subset _) rfl ha hb hab
  rw [sdiff_empty] at hv
  have hl (c : K) (hc : c ∈ s) : 131072 ≤ (triple u f univ a b c).card := by
    let M := (missed u f a ∪ missed u f b) ∪ missed u f c
    have hu : M.card ≤ 131070 := by
      refine (card_union_le ..).trans (Nat.add_le_add ?_ (hh c hc))
      exact (card_union_le ..).trans (Nat.add_le_add (hh a ha) (hh b hb))
    have ht : univ \ M ⊆ triple u f univ a b c := by
      intro i hi
      simp only [mem_sdiff,mem_univ,M,mem_union,missed,mem_filter,true_and] at hi
      simp only [triple,mem_filter,mem_univ,true_and]
      exact ⟨by_contra (fun h => hi (.inl (.inl h))),by_contra (fun h => hi (.inl (.inr h))),
        by_contra (fun h => hi (.inr h))⟩
    apply le_trans _ (card_le_card ht)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    omega
  rw [filter_eq_self.mpr hl] at hv
  omega
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
abbrev Vec := Fin 6 → K
abbrev Expr := RingN (Fin 6) K
def orbit (z : K) : Vec := fun i => σ^[i.val] z
theorem first (z : K) : orbit z 0 = z := rfl
theorem second (z : K) : orbit z 1 = σ z := by
  unfold orbit
  rw [show (1 : Fin 6).val = 1 from rfl,Function.iterate_one]
theorem injective : Function.Injective orbit :=
  fun a b he => (first a).symm.trans ((congrFun he 0).trans (first b))
def Simple (s : Finset K) (a : ℕ) (φ : K → K) :=
  ∃ P : Expr, P.totalDegree ≤ a ∧ ∀ z ∈ s, eval (orbit z) P = φ z
def Cost (s : Finset K) (a : ℕ) (f : Decoders) :=
  ∀ L : Polynomial K →ₗ[K] K, Simple s a (fun z => L (f z))
def level := 128400 * 70^6
def large (t : Finset K) := 128400 < t.card ∧
  ∀ P : Expr, P.totalDegree ≤ 7 →
    t.card < 10 * (t.filter fun z => eval (orbit z) P = 0).card →
    ∀ z ∈ t, eval (orbit z) P = 0
theorem focus (hs : level < s.card) : ∃ t ⊆ s, large t := focus_aux orbit injective hs
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem bound_in (h : Family u f s) (hg : ∀ z ∈ s, g z ≠ 0)
    (hr : Cost s 6 g) (hp : Cost s 7 (fun z => g z * f z))
    (ht : large t) (hs : t ⊆ s) : False := by
  have hn := ht.1
  have hh : Family u f t := h.sub hs
  have ha : ∀ z, (t.filter fun x => id x = z).card * 128400 ≤ t.card := by
    intro z
    have hsub : t.filter (fun x => id x = z) ⊆ {z} :=
      fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hm := many_splits (l := id) hh (card_pos.mp (by omega)) (fun _ h => h) ha
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 671) hm)
  obtain ⟨hh,hmiss⟩ := (mem_filter.mp hi).2
  obtain ⟨L,hgL,hL⟩ := Soft.first_coeff (g:=g) (s:=t) (by obtain ⟨z,hz⟩ := card_pos.mp (show 0 < t.card by omega);exact ⟨z,hz,hg z (hs hz)⟩) (P1.node i)
  obtain ⟨r,h₁,h₂⟩ := hr L
  obtain ⟨p,h₃,h₄⟩ := hp L
  let q : Expr := p - r * (C (u 0 i)+MvPolynomial.X 0*C (u 1 i))
  have hd : q.totalDegree ≤ 7 := by
    refine (totalDegree_sub _ _).trans (max_le h₃ ((totalDegree_mul _ _).trans
      (Nat.add_le_add h₁ (show _ ≤ 1 from ?_))))
    exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  have he (z : K) (hz : z ∈ t) : eval (orbit z) q = eval (orbit z) r * err u f z i := by
    simp only [q,map_sub,map_add,map_mul,eval_X,eval_C,h₂ z (hs hz),h₄ z (hs hz),
      hL z hz,err,mul_sub,first]
  have hzq : ∀ z ∈ t, eval (orbit z) q = 0 := by
    apply ht.2 q hd
    refine hh.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩
    rw [he z (mem_filter.mp hz).1,show err u f z i = 0 from (mem_filter.mp hz).2,mul_zero]
  have hzr : ∀ z ∈ t, eval (orbit z) r = 0 := by
    apply ht.2 r (h₁.trans (by decide))
    refine hmiss.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    have hm := (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨hm,(mul_eq_zero.mp ((he z hm).symm.trans (hzq z hm))).resolve_right
      (mem_filter.mp hz).2⟩
  obtain ⟨z,hz,hne⟩ := hgL
  exact hne ((h₂ z (hs hz)).symm.trans (hzr z hz))
theorem bound (h : Family u f s) (hg : ∀ z ∈ s, g z ≠ 0)
    (hr : Cost s 6 g) (hp : Cost s 7 (fun z => g z * f z)) : s.card ≤ level := by
  by_contra! hn
  obtain ⟨t,hs,ht⟩ := focus hn
  exact bound_in h hg hr hp ht hs
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
variable {φ ψ : K → K}
theorem Simple.const (c : K) : Simple s a (fun _ => c) :=
  ⟨C c,by simp,fun _ _ => eval_C _⟩
theorem Simple.sum {ι : Type*} {T : Finset ι} {U : ι → K → K}
    (hu : ∀ i ∈ T, Simple s a (U i)) : Simple s a (fun z => ∑ i ∈ T, U i z) := by
  unfold Simple at hu
  choose! P hd he using hu
  refine ⟨∑ i ∈ T, P i,totalDegree_finsetSum_le hd,fun z hz => ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i hi => he i hi z hz
theorem Simple.mul (hf : Simple s a φ) (hg : Simple s b ψ) :
    Simple s (a+b) (fun z => φ z * ψ z) := by
  obtain ⟨P,hp,hp'⟩ := hf
  obtain ⟨Q,hq,hq'⟩ := hg
  exact ⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun z hz => by
    rw [map_mul,hp' z hz,hq' z hz]⟩
theorem Simple.congr (hp : Simple s a φ) (he : ∀ z ∈ s, φ z = ψ z) : Simple s a ψ := by
  obtain ⟨P,hp,hv⟩ := hp
  exact ⟨P,hp,fun z hz => (hv z hz).trans (he z hz)⟩
theorem Cost.congr (hf : Cost s a f) (he : ∀ z ∈ s, f z = g z) : Cost s a g :=
  fun L => (hf L).congr (fun z hz => congrArg L (he z hz))
theorem Cost.of_coeff (hf : ∀ i, Simple s a (fun z => (f z).coeff i)) : Cost s a f := by
  intro L
  let N := s.sup fun z => (f z).natDegree
  let t := range (N+1)
  have he (i : ℕ) : Simple s a (fun z => (f z).coeff i * L (Polynomial.X^i)) :=
    (hf i).mul (Simple.const (a:=0) _)
  refine (Simple.sum (T:=t) (fun i _ => he i)).congr ?_
  intro z hz
  have hd : (f z).natDegree < N+1 := Nat.lt_succ_of_le
    (le_sup (f:=fun z => (f z).natDegree) hz)
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.C_mul',map_smul,smul_eq_mul]
theorem Cost.coeff (hf : Cost s a f) (i : ℕ) : Simple s a (fun z => (f z).coeff i) :=
  hf (Polynomial.lcoeff K i)
theorem Cost.mul (hf : Cost s a f) (hg : Cost s b g) :
    Cost s (a+b) (fun z => f z * g z) := by
  apply Cost.of_coeff
  intro i
  simp only [Polynomial.coeff_mul]
  exact Simple.sum (fun j _ => (hf.coeff j.1).mul (hg.coeff j.2))
theorem Cost.sub (hf : Cost s a f) (hg : Cost s a g) :
    Cost s a (fun z => f z - g z) := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  obtain ⟨Q,hq,hq'⟩ := hg L
  exact ⟨P-Q,(totalDegree_sub ..).trans (max_le hp hq),fun z hz => by
    rw [map_sub,hp' z hz,hq' z hz]; exact (map_sub L _ _).symm⟩
theorem Cost.const (P : Polynomial K) : Cost s a (fun _ => P) := fun _L => Simple.const _
theorem Cost.subset (hf : Cost s a f) (ht : t ⊆ s) : Cost t a f := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  exact ⟨P,hp,fun z hz => hp' z (ht hz)⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem six (x : K) : σ^[6] x = x := by
  change (frobenius K p)^[6] x = x
  rw [←coe_iterateFrobenius,iterateFrobenius_def]
  have hc : Fintype.card K = p^6 := Sol1.C64.native_field_card
  rw [←hc,FiniteField.pow_card]
theorem cycle (z : K) : orbit z ∘ (fun i : Fin 6 => i+1) = σ ∘ orbit z := by
  funext i
  change σ^[(i+1).val] z = σ (σ^[i.val] z)
  rw [←Function.iterate_succ_apply' σ i.val z]
  by_cases hi : i.val = 5
  · rw [hi,show (i+1).val = 0 from by omega]
    exact (six z).symm
  rw [show (i+1).val = i.val.succ from by omega]
theorem Simple.twist {φ : K → K} (hh : Simple s a φ) :
    Simple s a (fun z => σ (φ z)) := by
  obtain ⟨P,hp,he⟩ := hh
  refine ⟨rename (fun i : Fin 6 => i+1) (MvPolynomial.map σ P),
    (totalDegree_rename_le ..).trans
      ((totalDegree_le_of_support_subset (support_map_subset ..)).trans hp),?_⟩
  intro z hz
  rw [eval_rename,cycle,eval_map,←eval₂_comp,he z hz]
def turn : Polynomial K →+* Polynomial K := Polynomial.mapRingHom σ
theorem turn_coeff (P : Polynomial K) (i : ℕ) : (turn P).coeff i = σ (P.coeff i) :=
  Polynomial.coeff_map σ i
theorem Cost.turn (hf : Cost s a f) : Cost s a (fun z => Orbit.turn (f z)) := by
  apply Cost.of_coeff
  intro i
  exact (hf.coeff i).twist.congr (fun z _ => (turn_coeff _ _).symm)
theorem turned (P : Polynomial K) (n j : ℕ) :
    (turn^[n] P).coeff j = σ^[n] (P.coeff j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' σ,turn_coeff,ih]
theorem turn_six (P : Polynomial K) : turn^[6] P = P := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [turned,six]
theorem turn_degree (P : Polynomial K) : (turn P).natDegree = P.natDegree :=
  Polynomial.natDegree_map σ
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem Cost.add (hf : Cost s a f) (hg : Cost s a g) :
    Cost s a (fun z => f z+g z) := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  obtain ⟨Q,hq,hq'⟩ := hg L
  exact ⟨P+Q,(totalDegree_add ..).trans (max_le hp hq),fun z hz => by
    rw [map_add,hp' z hz,hq' z hz];exact (map_add L _ _).symm⟩
theorem Cost.neg (hf : Cost s a f) : Cost s a (fun z => -f z) :=
  ((Cost.const 0).sub hf).congr (fun _z _ => zero_sub _)
def cycleProd (P : Polynomial K) : ℕ → Polynomial K
  | 0 => 1
  | n+1 => P*turn (cycleProd P n)
theorem cycle_cost (hh : Cost s 1 h) (n : ℕ) :
    Cost s n (fun z => cycleProd (h z) n) := by
  induction n with
  | zero => exact Cost.const 1
  | succ n ih =>
    have hm := hh.mul ih.turn
    rw [add_comm 1] at hm
    exact hm
theorem cycle_height {P : Polynomial K} (hp : P ≠ 0) (n : ℕ) :
    cycleProd P n ≠ 0 ∧ (cycleProd P n).natDegree = n*P.natDegree := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih =>
    have ht : turn (cycleProd P n) ≠ 0 := Polynomial.map_ne_zero ih.1
    rw [cycleProd,Polynomial.natDegree_mul hp ht,turn_degree,ih.2,Nat.succ_mul,add_comm]
    exact ⟨mul_ne_zero hp ht,rfl⟩
variable {A B C : Decoders}
theorem telescope (P Q T : Polynomial K) (n : ℕ) :
    cycleProd P (n+1)*T-cycleProd Q (n+1)*turn^[n+1] T =
    turn (cycleProd P n)*(P*T-Q*turn T) +
      Q*turn (cycleProd P n*T-cycleProd Q n*turn^[n] T) := by
  rw [cycleProd,cycleProd,Function.iterate_succ_apply',map_sub,map_mul,map_mul]
  ring
theorem chain (ha : Cost s 1 A) (hb : Cost s 1 B)
    (hr : Cost s 2 (fun z => A z*f z - B z*turn (f z))) (n : ℕ) :
    Cost s (n+1) (fun z => cycleProd (A z) n*f z-cycleProd (B z) n*turn^[n] (f z)) := by
  induction n with
  | zero =>
    exact (Cost.const 0).congr (fun z _ => by simp [cycleProd])
  | succ n ih =>
    have h₁ := ((cycle_cost ha n).turn).mul hr
    have h₂ := hb.mul ih.turn
    rw [add_comm 1] at h₂
    exact (h₁.add h₂).congr (fun z _ => (telescope _ _ _ _).symm)
def det (A B : Decoders) : Decoders :=
  fun z => cycleProd (A z) 6 - cycleProd (-B z) 6
theorem det_bound (h : Family u f s) (ha : Cost s 1 A) (hb : Cost s 1 B)
    (hc : Cost s 2 C) (he : ∀ z ∈ s, A z*f z + B z*primeMap f z = C z) :
    (s.filter (fun z => det A B z ≠ 0)).card ≤ level := by
  let t := s.filter fun z => det A B z ≠ 0
  have ht : t ⊆ s := filter_subset _ _
  have hv : Cost s 2 (fun z => A z*f z - (-B z)*turn (f z)) := by
    apply hc.congr
    intro z hz
    rw [neg_mul,sub_neg_eq_add,←he z hz]
    rfl
  refine bound (g:=det A B) (h.sub ht) (fun z hz => (mem_filter.mp hz).2)
    (((cycle_cost ha 6).sub (cycle_cost hb.neg 6)).subset ht) ?_
  refine ((chain ha hb.neg hv 6).subset ht).congr ?_
  intro z hz
  rw [det,sub_mul,turn_six]
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
variable {ι : Type*} {A : Type*} [CommRing A] [IsDomain A] {w : ι → ℕ}
  {p q : MvPolynomial ι A}
open Finsupp (weight)
omit [IsDomain A] in
theorem cap_iff : WeightCap w n p ↔ weightedTotalDegree w p ≤ n :=
  (Finset.sup_le_iff (f:=weight w) (s:=p.support)).symm
omit [IsDomain A] in
theorem face_ne {i : ι →₀ ℕ} (hi : i ∈ p.support) (hw : weight w i = n) :
    weightedHomogeneousComponent w n p ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial ι A => p.coeff i) h
  rw [coeff_weightedHomogeneousComponent,ite_eq_left hw] at this
  exact MvPolynomial.mem_support_iff.mp hi this
theorem face_mul {i j : ι →₀ ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support)
    (hs : ∀ x ∈ p.support, ∀ y ∈ q.support,
       weight w x + weight w y = weight w i + weight w j →
       weight w x = weight w i ∧ weight w y = weight w j) :
    ∃ z ∈ (p*q).support, weight w z = weight w i + weight w j := by
  let U := weightedHomogeneousComponent w (weight w i) p
  let V := weightedHomogeneousComponent w (weight w j) q
  have hu : U ≠ 0 := face_ne hi rfl
  have hv : V ≠ 0 := face_ne hj rfl
  obtain ⟨z,hz⟩ := support_nonempty.mpr (mul_ne_zero hu hv)
  have he : weight w z = weight w i + weight w j :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous (w:=w) _ p).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ q)) (MvPolynomial.mem_support_iff.mp hz)
  refine ⟨z,MvPolynomial.mem_support_iff.mpr ?_,he⟩
  suffices (p*q).coeff z = (U*V).coeff z by rw [this]; exact MvPolynomial.mem_support_iff.mp hz
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  change p.coeff x * q.coeff y = U.coeff x * V.coeff y
  unfold U V
  rw [coeff_weightedHomogeneousComponent,coeff_weightedHomogeneousComponent]
  by_cases hx : p.coeff x = 0
  · simp [hx]
  by_cases hy : q.coeff y = 0
  · simp [hy]
  have hz' : x+y=z := mem_antidiagonal.mp hxy
  obtain ⟨h₁,h₂⟩ := hs x (MvPolynomial.mem_support_iff.mpr hx) y (MvPolynomial.mem_support_iff.mpr hy)
    (by rw [←map_add,hz',he])
  rw [ite_eq_left h₁,ite_eq_left h₂]
theorem cap_mul {w : ι → ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedTotalDegree w (p*q) = weightedTotalDegree w p + weightedTotalDegree w q := by
  apply le_antisymm (cap_iff.mp ((cap_iff.mpr le_rfl).mul (cap_iff.mpr le_rfl)))
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hp) (weight w)
  obtain ⟨j,hj,hf⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hq) (weight w)
  change weightedTotalDegree w p = _ at he
  change weightedTotalDegree w q = _ at hf
  have hs (x) (hx : x ∈ p.support) (y) (hy : y ∈ q.support)
      (h : weight w x + weight w y = weight w i + weight w j) :
      weight w x = weight w i ∧ weight w y = weight w j := by
    have ha := le_weightedTotalDegree w hx
    have hb := le_weightedTotalDegree w hy
    omega
  obtain ⟨z,hz,hz'⟩ := face_mul hi hj hs
  rw [he,hf,←hz']
  exact le_weightedTotalDegree _ hz
def depth (w : ι → ℕ) (m : ℕ) (p : MvPolynomial ι A) :=
  ∀ a ∈ p.support, m ≤ weight w a
theorem depth_cancel {i : ι →₀ ℕ} (hi : i ∈ p.support) (hw : weight w i ≤ n)
    (hd : depth w (m+n) (p*q)) : depth w m q := by
  intro z hz
  obtain ⟨x,hx,ha⟩ := exists_min_image _ (weight w) ⟨i,hi⟩
  obtain ⟨y,hy,hb⟩ := exists_min_image _ (weight w) ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := face_mul (w:=w) hx hy (by
    intro l hl r hr hh
    have := ha l hl
    have := hb r hr
    omega)
  have := hd v hv
  have := ha _ hi
  have := hb _ hz
  omega
end Koala73.Slices.Cut
end
end
end GroupLegacyPart119

section GroupLegacyPart120
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
def narrow (R : Bi) (H : ℕ) : Prop := ∀ j, (R.coeff j).natDegree ≤ H
variable {R S : Polynomial (Polynomial F)}
theorem narrow.add (hR : narrow R H) (hS : narrow S H) : narrow (R+S) H := by
  intro j
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hR _) (hS _))
theorem narrow.mul (hR : narrow R H) (hS : narrow S a) : narrow (R*S) (H+a) := by
  intro j
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hR i.1) (hS i.2))
theorem narrow.zero (hR : narrow R H) (h : H < s.card)
    (he : ∀ z ∈ s, R.map (evalRingHom z) = 0) : R = 0 := by
  ext j
  suffices R.coeff j = 0 by simp [this]
  by_contra hn
  refine (h.not_ge ((card_le_natDegree_of_injOn_of_eval_eq_zero hn
    Function.injective_id.injOn ?_).trans (hR _)))
  intro z hz
  change (evalRingHom z) (R.coeff j) = 0
  simpa only [coeff_map,coeff_zero] using
    congrArg (fun P : F[X] => P.coeff j) (he z hz)
abbrev Grid (F : Type*) (d a : ℕ) := Fin d → Fin a → F
def poly (v : Grid F d a) : Bi := ofFn d (fun i => ofFn a (v i))
theorem poly_zero {v : Grid F d a} (hv : poly v = 0) : v = 0 := by
  have h : (fun i => ofFn a (v i)) = 0 :=
    injective_ofFn d (by rw [ofFn_zero];exact hv)
  funext i
  apply injective_ofFn a
  simpa using congrFun h i
theorem poly_narrow (ha : 0 < a) (v : Grid F d a) : narrow (poly v) (a-1) := by
  intro j
  unfold poly
  by_cases h : j < d
  · rw [ofFn_coeff_eq_val_of_lt _ h]
    have h' := ofFn_natDegree_lt ha (v ⟨j,h⟩)
    omega
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),natDegree_zero]; omega
def atZ (z : F) (v : Grid F d a) : F[X] :=
  ofFn d fun i => eval z (ofFn a (v i))
theorem poly_at (z : F) (v : Grid F d a) :
    (poly v).map (evalRingHom z) = atZ z v := by
  ext j
  unfold poly atZ
  rw [coeff_map]
  by_cases h : j < d
  · rw [ofFn_coeff_eq_val_of_lt _ h,ofFn_coeff_eq_val_of_lt _ h];rfl
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),map_zero]
theorem atZ_add (z : F) (v w : Grid F d a) : atZ z (v+w) = atZ z v + atZ z w := by
  unfold atZ
  rw [← map_add]
  congr 1
  funext i
  simp [eval_add]
theorem atZ_smul (z c : F) (v : Grid F d a) : atZ z (c • v) = c • atZ z v := by
  unfold atZ
  rw [← map_smul]
  congr 1
  funext i
  simp [eval_smul]
def splice (s : Finset F) (p q : F → F[X]) (d a n : ℕ) :
    Grid F d a × Grid F d a →ₗ[F] (s → Fin n → F) where
  toFun v z i := (atZ z.val v.1 * p z.val + atZ z.val v.2 * q z.val).coeff i
  map_add' := by
    intro v w
    funext z i
    simp only [Prod.fst_add,Prod.snd_add,atZ_add,add_mul,coeff_add,Pi.add_apply]
    abel
  map_smul' := by
    intro c v
    funext z i
    simp only [Prod.smul_fst,Prod.smul_snd,atZ_smul,smul_mul_assoc,←smul_add,
      Polynomial.coeff_smul,RingHom.id_apply,Pi.smul_apply]
end Koala73.Square
end
end
end GroupLegacyPart120

section GroupLegacyPart121
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
theorem small_kernel (s : Finset F) (p q : F → F[X]) (hd : 0 < d)
    (hp : ∀ z ∈ s, (p z).natDegree ≤ e) (hq : ∀ z ∈ s, (q z).natDegree ≤ e)
    (hc : s.card*(d+e) < d*a+d*a) :
    ∃ v w : Grid F d a, (v,w) ≠ 0 ∧ ∀ z ∈ s, atZ z v * p z + atZ z w * q z = 0 := by
  let M := splice s p q d a (d+e)
  have hf : finrank F (s → Fin (d+e) → F) <
      finrank F (Grid F d a × Grid F d a) := by
    simpa only [Grid,finrank_prod,finrank_pi_fintype,finrank_pi,finrank_fin_fun,
      finrank_self,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,smul_eq_mul,mul_one] using hc
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := M) hf
  obtain ⟨⟨v,w⟩,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v,w,hn,fun z hz => ?_⟩
  have hdeg : (atZ z v * p z + atZ z w * q z).natDegree < d+e :=
    (natDegree_add_le ..).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (ofFn_natDegree_lt hd _) (hp z hz)))
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (ofFn_natDegree_lt hd _) (hq z hz))))
  have hm : M (v,w) = 0 := hv
  ext i
  by_cases hi : i < d+e
  · rw [coeff_zero]
    exact congrFun (congrFun hm ⟨z,hz⟩) ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (le_of_not_gt hi)),coeff_zero]
theorem price {R S : Polynomial (Polynomial F)}
    (hR : narrow R H) (hS : narrow S H)
    (hf : ∀ U V : Bi, U.natDegree < d → V.natDegree < d → U*R+V*S=0 → U=0 ∧ V=0)
    (hd : 0 < d) (p q t : F → F[X])
    (hp : ∀ z ∈ s, (p z).natDegree ≤ e) (hq : ∀ z ∈ s, (q z).natDegree ≤ e)
    (h₁ : ∀ z ∈ s, R.map (evalRingHom z) = p z * t z)
    (h₂ : ∀ z ∈ s, S.map (evalRingHom z) = q z * t z) :
    s.card*(d-e) ≤ 2*d*H := by
  by_contra! h
  have he : e < d := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh,mul_zero] at h
    omega
  rw [Nat.mul_sub,mul_assoc,mul_comm s.card d] at h
  have ha : H < s.card := by
    by_contra! hh
    have ht := Nat.mul_le_mul_right d hh
    rw [mul_comm s.card d,mul_comm H d] at ht
    omega
  have hlt : s.card*(d+e) < d*(s.card-H)+d*(s.card-H) := by
    rw [Nat.mul_sub,mul_add,mul_comm s.card d]
    omega
  obtain ⟨v,w,hvw,h0⟩ := small_kernel s p q hd hp hq hlt
  have hz := ((poly_narrow (Nat.sub_pos_of_lt ha) v).mul hR).add
    ((poly_narrow (Nat.sub_pos_of_lt ha) w).mul hS)
  have hzero : poly v * R + poly w * S = 0 := by
    apply hz.zero (s := s) (by omega)
    intro z hzs
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,poly_at,poly_at,
      h₁ z hzs,h₂ z hzs,←mul_assoc,←mul_assoc,←add_mul,h0 z hzs,zero_mul]
  obtain ⟨hv,hw⟩ := hf _ _ (ofFn_natDegree_lt hd _) (ofFn_natDegree_lt hd _) hzero
  exact hvw (Prod.ext (poly_zero hv) (poly_zero hw))
end Koala73.Square
end
end
end GroupLegacyPart121

section GroupLegacyPart122
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
variable {R S : Polynomial (Polynomial F)}
theorem transpose (R : Bi) (i j : ℕ) :
    ((Bivariate.swap R).coeff j).coeff i = (R.coeff i).coeff j := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h : i = n
    · simp [h]
    · simp [h,coeff_monomial_of_ne]
theorem narrow_iff : narrow R H ↔ (Bivariate.swap R).natDegree ≤ H := by
  simp only [narrow,natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j hj
    ext i
    rw [transpose,coeff_zero,h i j hj]
  intro h i j hj
  rw [← transpose,h j hj,coeff_zero]
theorem narrow.factor (hn : R ≠ 0) (h : narrow R H) (hd : S ∣ R) : narrow S H := by
  rw [narrow_iff] at h ⊢
  apply le_trans _ h
  apply natDegree_le_of_dvd (map_dvd Bivariate.swap hd)
  exact (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr hn
theorem narrow.pow (h : narrow R H) (m : ℕ) : narrow (R^m) (m*H) := by
  rw [narrow_iff] at h ⊢
  rw [map_pow,natDegree_pow]
  exact Nat.mul_le_mul_left _ h
theorem narrow.mono (hR : narrow R H) (h : H ≤ n) : narrow R n :=
  fun i => (hR i).trans h
theorem narrow.const (f : F[X]) (h : f.natDegree ≤ H) : narrow (C f) H := by
  rw [narrow_iff,Bivariate.swap_C]
  exact natDegree_map_le.trans h
theorem narrow.few (hn : R ≠ 0) (h : narrow R H) (s : Finset F) :
    (s.filter fun z => R.map (evalRingHom z) = 0).card ≤ H :=
  le_of_not_gt fun hc => hn (h.zero hc fun z hz => (mem_filter.mp hz).2)
end Koala73.Square
end
end
end GroupLegacyPart122

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart115
import ProximityPrize.SubmissionLower.LegacyPart071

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

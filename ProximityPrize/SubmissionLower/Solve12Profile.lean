import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Core

/-!
Restrict all early subproducts, including the product used as the head.
The input of this calculation is the dimension sum of Part21.U.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part28 (earlyLayer mass supportSize)
open Part41 (prefixMass)
open Proof08 (RowCheck certify early_caps)
open scoped Classical BigOperators

/-- Low cap on the total for each attainable positive index. -/
def lastB:ℕ → ℕ
  | 3 => 36
  | 4 => 34
  | 5 => 32
  | 6 => 29
  | 7 => 26
  | 8 => 23
  | 9 => 18
  | 10 => 12
  | 11 => 4
  | _ => 0

def State (b j:ℕ):Prop:=
  (b = 0 ∧ j = 0) ∨ (3 ≤ j ∧ j ≤ 11 ∧ j ≤ 3*b ∧ b ≤ lastB j)

variable {w:Word} {H:Head w} {b j:ℕ}

theorem sum_eq (d:ℕ → ℕ) (n:ℕ) :
    (∑ i ∈ Icc 1 n,d i) = prefixMass d n:=by
  symm
  unfold prefixMass
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have:=mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ k _ e
    omega
  · intro i hi
    obtain ⟨h₁,h₂⟩:=mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

def Needed (b j:ℕ):=
  mass ≤ 10*supportSize + prefixMass (earlyLayer b j) 93380

private theorem reject {a i p q r:ℕ} (hne:Needed b j)
    (hb:a ≤ b) (hj:i ≤ j) (h:RowCheck a i 11 p q r)
    (h₁: ∀ u ≤ p,13920-u*i ≤ 32160-u*a)
    (h₂: ∀ u,p < u → u ≤ q → 32160-u*a ≤ 13920-u*i):False:=
  (certify h h₁ h₂ (early_caps hb hj) 93380).not_ge hne

-- The new mass admits (4,11). The retained part will be empty
-- there by the transverse order test at layer 1069.
theorem allowed (h:Needed b j) (hj:3 ≤ j) (hi:j ≤ 3*b):State b j:=by
  have hj' : j ≤ 11:=by
    by_contra! bad
    exact reject (p:=1160) (q:=1160) (r:=1160) h (by omega:4 ≤ b) (by omega:12 ≤ j)
        (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  refine Or.inr ⟨hj,hj',hi,?_⟩
  by_contra! bad
  interval_cases j
  · have hb:37 ≤ b:=bad
    exact reject (p:=536) (q:=616) (r:=869) h hb (le_refl 3)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:35 ≤ b:=bad
    exact reject (p:=588) (q:=669) (r:=918) h hb (le_refl 4)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:33 ≤ b:=bad
    exact reject (p:=651) (q:=733) (r:=974) h hb (le_refl 5)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:30 ≤ b:=bad
    exact reject (p:=760) (q:=843) (r:=1072) h hb (le_refl 6)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:27 ≤ b:=bad
    exact reject (p:=912) (q:=990) (r:=1191) h hb (le_refl 7)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:24 ≤ b:=bad
    exact reject (p:=1140) (q:=1200) (r:=1340) h hb (le_refl 8)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:19 ≤ b:=bad
    exact reject (p:=1546) (q:=1546) (r:=1546) h hb (le_refl 9)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:13 ≤ b:=bad
    exact reject (p:=1392) (q:=1392) (r:=1392) h hb (le_refl 10)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:5 ≤ b:=bad
    exact reject (p:=1265) (q:=1265) (r:=1265) h hb (le_refl 11)
        (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)

theorem subproduct (h:H.state b j):State b j:=by
  obtain ⟨h,S,hS,rfl,rfl⟩:=h
  rcases h with hz | h
  · exact Or.inl hz
  rw [sum_eq] at h
  rcases S.eq_empty_or_nonempty with he | ⟨f,hf⟩
  · rw [he,sum_empty,sum_empty]
    exact Or.inl ⟨rfl,rfl⟩
  have h₁:3 ≤ (shape4 f).j:=by
    have:= (H.top f (hS hf)).1
    have:= (Proof07.index_range f).2
    omega
  refine allowed h (h₁.trans (single_le_sum (f:=fun g => (shape4 g).j)
    (fun _ _ => Nat.zero_le _) hf)) ?_
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  have:=Proof07.index_range g
  omega

/-- There is one source, even when the strategy later uses the divided equation. -/
theorem source (w:Word):Proof08.Source (Part21.U w):=
  ⟨⟨Part21.layers,source_mass w⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩

theorem dimension (H:Head w) (ht:0 < (shape4 H.product).t) (i:ℕ) :
    dim w (10+i) ≤ earlyLayer (shape4 H.product).b (shape4 H.product).j i:=
  Proof08.individual_rank (source w) H.ne ht
    (show Proof08.ByDelay (Part21.U w) H.product 10 from fun k _ h => H.early.span k h) i

theorem needed (H:Head w) (ht:0 < (shape4 H.product).t) :
    Needed (shape4 H.product).b (shape4 H.product).j:=by
  unfold Needed prefixMass
  refine (shifted_mass_fixed w).trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro i _
  rw [Nat.add_assoc]
  exact dimension H ht (i+1)

theorem head_state (H:Head w):State (shape4 H.product).b (shape4 H.product).j:=by
  rcases H.factors.eq_empty_or_nonempty with he | ⟨f,hf⟩
  · rw [H.shape.1,H.shape.2.1,he,sum_empty,sum_empty]
    exact Or.inl ⟨rfl,rfl⟩
  have ht:0 < (shape4 H.product).t:=by
    rw [H.shape.2.2]
    exact lt_of_lt_of_le (H.top f hf).1 (single_le_sum (f:=fun g => (shape4 g).t)
      (fun _ _ => Nat.zero_le _) hf)
  obtain ⟨hi,hj⟩:=Proof07.index_range H.product
  exact allowed (needed H ht) (by omega) (by omega)

theorem head_weight (H:Head w) :
    (shape4 H.product).b + 5*(shape4 H.product).j ≤ 63:=by
  rw [H.shape.1,H.shape.2.1,mul_sum,← sum_add_distrib]
  exact H.weight_le

theorem head_third (H:Head w) (hj:3 ≤ (shape4 H.product).j) :
    Part28.third (shape4 H.product).b (shape4 H.product).j ≤ (shape4 H.product).t:=by
  apply Proof08.third_le
  rw [H.shape.2.1] at hj
  rw [H.shape.2.2]
  rcases H.factors.eq_empty_or_nonempty with h | ⟨f,hf⟩
  · rw [h,sum_empty] at hj
    omega
  exact lt_of_lt_of_le (H.top f hf).1 (single_le_sum (f:=fun g => (shape4 g).t)
    (fun _ _ => Nat.zero_le _) hf)

end
end Koala6979.Solve12

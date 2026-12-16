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
  | 3 => 42
  | 4 => 41
  | 5 => 38
  | 6 => 36
  | 7 => 34
  | 8 => 31
  | 9 => 28
  | 10 => 23
  | 11 => 17
  | 12 => 10
  | _ => 0

def State (b j:ℕ):Prop:=
  (b = 0 ∧ j = 0) ∨ (3 ≤ j ∧ j ≤ 12 ∧ j ≤ 3*b ∧ b ≤ lastB j)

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

theorem source (w:Word):Proof08.Source (Part21.U w):=
  ⟨⟨Part21.layers,source_mass w⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩


def Needed (b j:ℕ):Prop:=
  ∃ n,mass ≤ (Proof08.floor85 j-1)*supportSize + prefixMass (earlyLayer b j) n

private theorem reject {a i e p q r:ℕ} (hne:Needed b j) (he:Proof08.floor85 j=e)
    (hb:a ≤ b) (hj:i ≤ j) (h:RowCheck a i e p q r)
    (h₁: ∀ u ≤ p,13920-u*i ≤ 32160-u*a)
    (h₂: ∀ u,p < u → u ≤ q → 32160-u*a ≤ 13920-u*i):False:=by
  obtain ⟨n,hn⟩:=hne
  rw [he] at hn
  exact (certify h h₁ h₂ (early_caps hb hj) n).not_ge hn

theorem allowed (h:Needed b j) (hj:3 ≤ j) (hi:j ≤ 3*b):State b j:=by
  have hj' : j ≤ 12:=by
    by_contra! bad
    have e:Proof08.floor85 j=15:=by unfold Proof08.floor85; split <;> omega
    exact reject (p:=1070) (q:=1070) (r:=1070) h e (by omega:5 ≤ b) (by omega:13 ≤ j)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  refine Or.inr ⟨hj,hj',hi,?_⟩
  by_contra! bad
  interval_cases j
  · have hb:43 ≤ b:=bad
    exact reject (p:=456) (q:=525) (r:=747) (e:=14) h rfl hb (le_refl 3)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:42 ≤ b:=bad
    exact reject (p:=480) (q:=549) (r:=765) (e:=14) h rfl hb (le_refl 4)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:39 ≤ b:=bad
    exact reject (p:=536) (q:=608) (r:=824) (e:=14) h rfl hb (le_refl 5)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:37 ≤ b:=bad
    exact reject (p:=588) (q:=660) (r:=869) (e:=14) h rfl hb (le_refl 6)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:35 ≤ b:=bad
    exact reject (p:=651) (q:=722) (r:=918) (e:=14) h rfl hb (le_refl 7)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:32 ≤ b:=bad
    exact reject (p:=760) (q:=828) (r:=1005) (e:=14) h rfl hb (le_refl 8)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:29 ≤ b:=bad
    exact reject (p:=912) (q:=970) (r:=1108) (e:=15) h rfl hb (le_refl 9)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:24 ≤ b:=bad
    exact reject (p:=1302) (q:=1315) (r:=1340) (e:=15) h rfl hb (le_refl 10)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:18 ≤ b:=bad
    exact reject (p:=1265) (q:=1265) (r:=1265) (e:=14) h rfl hb (le_refl 11)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
  · have hb:11 ≤ b:=bad
    exact reject (p:=1160) (q:=1160) (r:=1160) (e:=15) h rfl hb (le_refl 12)
      (by unfold RowCheck; decide) (by intros; omega) (by intros; omega)
/-- A subproduct of total index below nine cannot contain a factor
of index twelve. This saves one layer on every factor at once. -/
theorem subproduct (h:H.state b j):State b j:=by
  obtain ⟨_,S,hS,rfl,rfl⟩:=h
  rcases S.eq_empty_or_nonempty with he | ⟨f,hf⟩
  · rw [he,sum_empty,sum_empty]
    exact Or.inl ⟨rfl,rfl⟩
  let G:= ∏ a ∈ S,a
  have hn: ∀ a ∈ S,a ≠ 0:=fun a ha => (H.irr a (hS ha)).ne_zero
  have he:=shape_product S id hn
  have hshape: (shape4 G).b = (∑ a ∈ S,(shape4 a).b) ∧
      (shape4 G).j = (∑ a ∈ S,(shape4 a).j) ∧
      (shape4 G).t = ∑ a ∈ S,(shape4 a).t:=he
  have ht:1 ≤ (shape4 G).t:=by
    rw [hshape.2.2]
    exact Nat.le_trans (H.top f (hS hf)).1
      (single_le_sum (f:=fun a => (shape4 a).t) (fun _ _ => Nat.zero_le _) hf)
  have hearly:DelayLE w G (Proof08.floor85 (shape4 G).j-1):=by
    intro k W hW
    refine prod_power_dvd S (fun a ha c hc => H.rel a (hS ha) c (hS hc)) ?_
    intro g hg
    have hj:(shape4 g).j ≤ (shape4 G).j:=by
      rw [hshape.2.1]
      exact single_le_sum (f:=fun a => (shape4 a).j) (fun _ _=>Nat.zero_le _) hg
    have jump : (shape4 g).j=(shape4 G).j ∨ (shape4 g).j+3≤(shape4 G).j:=by
      rw [hshape.2.1,←sum_erase_add _ _ hg]
      rcases (S.erase g).eq_empty_or_nonempty with hempty|⟨a,ha⟩
      · simp [hempty]
      have ht:=(H.top a (hS (mem_of_mem_erase ha))).1
      obtain ⟨hb,hj⟩:=Proof07.index_range a
      have hh:=(single_le_sum (f:=fun a => (shape4 a).j) (fun _ _=>Nat.zero_le _) ha)
      right
      rw [Nat.add_comm (shape4 g).j]
      exact Nat.add_le_add_right ((show 3≤(shape4 a).j by omega).trans hh) _
    refine (pow_dvd_pow g ?_).trans (H.selected g (hS hg) k W hW)
    unfold Proof08.floor85
    split_ifs <;> omega
  rw [← hshape.1,← hshape.2.1]
  obtain ⟨hi,hj⟩:=Proof07.index_range G
  refine allowed ?_ (by omega) (by omega)
  exact Proof08.individual_test (source w) (show G ≠ 0 from prod_ne_zero_iff.mpr hn)
    ht (d:=Proof08.floor85 (shape4 G).j-1) (fun k _ h => hearly.span k h)

theorem head_state (H:Head w):State (shape4 H.product).b (shape4 H.product).j:=by
  apply subproduct (H:=H)
  refine ⟨?_,H.factors,le_rfl,H.shape.1.symm,H.shape.2.1.symm⟩
  rw [H.shape.1,H.shape.2.1]
  exact H.feasible _ le_rfl

theorem head_weight (H:Head w) :
    (shape4 H.product).b + 5*(shape4 H.product).j ≤ 73:=by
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

import ProximityPrize.SubmissionLower.ExtendedHead
import ProximityPrize.SubmissionLower.DuoSource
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
  have bound:=Duo.head duoFacts (duoData w) (by decide)
    (show G ≠ 0 from prod_ne_zero_iff.mpr hn)
    (b:=(shape4 G).b) (j:=(shape4 G).j) rfl rfl ht
    (by omega) (by omega) (fun k _ h => hearly.span k h)
  exact Or.inr ⟨by omega,bound.1,by omega,bound.2⟩

theorem head_state (H:Head w):State (shape4 H.product).b (shape4 H.product).j:=by
  apply subproduct (H:=H)
  refine ⟨?_,H.factors,le_rfl,H.shape.1.symm,H.shape.2.1.symm⟩
  rw [H.shape.1,H.shape.2.1]
  exact H.feasible _ le_rfl

theorem state_weight {b j:ℕ} (h:State b j) : b + 5*j ≤ 77 := by
  rcases h with h | ⟨hlo,hhi,_,hb⟩
  · omega
  interval_cases j <;> norm_num [lastB] at hb <;> omega

theorem head_weight (H:Head w) :
    (shape4 H.product).b + 5*(shape4 H.product).j ≤ 77 :=
  state_weight (head_state H)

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

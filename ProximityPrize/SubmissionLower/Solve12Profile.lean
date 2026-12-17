import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Exact91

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
  | 3 => 47
  | 4 => 45
  | 5 => 43
  | 6 => 41
  | 7 => 39
  | 8 => 36
  | 9 => 33
  | 10 => 30
  | 11 => 25
  | 12 => 20
  | 13 => 13
  | _ => 0

def State (b j:ℕ):Prop:=
  (b = 0 ∧ j = 0) ∨ (3 ≤ j ∧ j ≤ 13 ∧ j ≤ 3*b ∧ b ≤ lastB j)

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
  ⟨⟨Part21.layers,le_trans (by decide : Part28.mass ≤ Part41.sourceMass) (source_mass w)⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩


theorem fits95 (w:Word) (i:ℕ) (W:Jets) (h:W∈Part21.U w i) :
    W.support ⊆ Koala6978.Jet4.Row4Bank24000.jetColumns24000 :=
  Part21.support_spanAt (w:=w) (t:=Part21.limit i) h

theorem allowed {f:Jets} (hn:f≠0) (ht:1≤(shape4 f).t)
    (h:Proof08.ByDelay (Part21.U w) f (Proof08.floor85 (shape4 f).j - 1))
    (hj:3 ≤ (shape4 f).j) (hi:(shape4 f).j ≤ 3*(shape4 f).b):
    State (shape4 f).b (shape4 f).j:=by
  generalize hb : (shape4 f).b=b at *
  generalize ha : (shape4 f).j=j at *
  have hj' : j ≤ 13:=by
    by_contra! bad
    have e:Proof08.floor85 j=15:=by unfold Proof08.floor85; split <;> omega
    rw [e] at h
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_5_14
  refine Or.inr ⟨hj,hj',hi,?_⟩
  by_contra! bad
  interval_cases j
  · change 47 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_48_3
  · change 45 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_46_4
  · change 43 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_44_5
  · change 41 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_42_6
  · change 39 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_40_7
  · change 36 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_37_8
  · change 33 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_34_9
  · change 30 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_31_10
  · change 25 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_26_11
  · change 20 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_21_12
  · change 13 < b at bad
    exact Proof08.clear95 (source w) hn h (fits95 w) (by omega) (by omega) ht _ Proof08.ex95_14_13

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
    have := gate91_le (shape4 g)
    unfold Proof08.floor85
    split_ifs at this ⊢ <;> omega
  rw [← hshape.1,← hshape.2.1]
  obtain ⟨hi,hj⟩:=Proof07.index_range G
  have hh:Proof08.ByDelay (Part21.U w) G (Proof08.floor85 (shape4 G).j-1):=
    fun k _ h => hearly.span k h
  have hnG:G≠0:=prod_ne_zero_iff.mpr hn
  exact allowed hnG ht hh (by omega) (by omega)

/-- A single factor has stricter admissibility than a compound head. -/
def Solo (b j : ℕ) : Prop :=
  State b j ∧ (j=9 → b≤31) ∧ (j=10 → b≤27) ∧ (j=11 → b≤21) ∧ (j=12 → b≤16) ∧ (j=13 → b≤10)

theorem solo_factor {w:Word} {H:Head w} {g:Jets} (hg:g∈H.factors) :
    Solo (shape4 g).b (shape4 g).j:=by
  have st:State (shape4 g).b (shape4 g).j:=by
    apply subproduct (H:=H)
    have h: ({g}:Finset Jets) ⊆ H.factors:=Finset.singleton_subset_iff.mpr hg
    refine ⟨?_,{g},h,by simp,by simp⟩
    simpa only [Finset.sum_singleton] using H.feasible {g} h
  have hn:=(H.irr g hg).ne_zero
  have ht:=(H.top g hg).1
  have sel:DelayLE w g (gate91 (shape4 g)):=H.selected g hg
  have hd:Proof08.ByDelay (Part21.U w) g (gate91 (shape4 g)):=fun i _ h => sel.span i h
  refine ⟨st,?_,?_,?_,?_,?_⟩
  · intro hj
    by_contra! h
    have hh:(shape4 g).b≤33:=by
      rcases st with he|⟨_,_,_,hz⟩
      · omega
      rw [hj] at hz
      exact hz
    interval_cases he:(shape4 g).b
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_32_9
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_33_9
  · intro hj
    by_contra! h
    have hh:(shape4 g).b≤30:=by
      rcases st with he|⟨_,_,_,hz⟩
      · omega
      rw [hj] at hz
      exact hz
    interval_cases he:(shape4 g).b
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_28_10
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_29_10
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_30_10
  · intro hj
    by_contra! h
    have hh:(shape4 g).b≤25:=by
      rcases st with he|⟨_,_,_,hz⟩
      · omega
      rw [hj] at hz
      exact hz
    interval_cases he:(shape4 g).b
    · simp [gate91,he,hj] at hd
      refine Proof08.block108 (source w) ⟨_,source_mass108 w⟩ hn (fits95 w)
        (b:=22) (j:=11) he.ge hj.ge ht (fun i => i-4) hd 1269 ?_ ?_
      · intro k hk
        exact Or.inr (by omega)
      · decide +kernel
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_23_11
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_24_11
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_25_11
  · intro hj
    by_contra! h
    have hh:(shape4 g).b≤20:=by
      rcases st with he|⟨_,_,_,hz⟩
      · omega
      rw [hj] at hz
      exact hz
    interval_cases he:(shape4 g).b
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_17_12
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_18_12
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_19_12
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_20_12
  · intro hj
    by_contra! h
    have hh:(shape4 g).b≤13:=by
      rcases st with he|⟨_,_,_,hz⟩
      · omega
      rw [hj] at hz
      exact hz
    interval_cases he:(shape4 g).b
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_11_13
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_12_13
    · simp [gate91,he,hj] at hd
      exact Proof08.clear95 (source w) hn hd (fits95 w) he.ge hj.ge ht _ Proof08.ex95_13_13

theorem head_state (H:Head w):State (shape4 H.product).b (shape4 H.product).j:=by
  apply subproduct (H:=H)
  refine ⟨?_,H.factors,le_rfl,H.shape.1.symm,H.shape.2.1.symm⟩
  rw [H.shape.1,H.shape.2.1]
  exact H.feasible _ le_rfl

theorem head_weight (H:Head w) :
    (shape4 H.product).b + 5*(shape4 H.product).j ≤ 80:=by
  rw [H.shape.1,H.shape.2.1,mul_sum,← sum_add_distrib]
  exact H.weight_le.trans (by decide)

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

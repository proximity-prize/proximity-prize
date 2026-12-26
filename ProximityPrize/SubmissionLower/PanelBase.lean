import ProximityPrize.SubmissionLower.MixedTotal
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

variable {c i j w l x start : ℕ} {P : RowPlan} {g : ℕ → ℕ}

namespace RowPlan

theorem leaf_one (h : P.Sound g) (hc : P.valid i j=true) :
    P.leaf i j 1 0 1 = ∑ t ∈ Ico i j,g t := by
  have he : gridSum P.eval P.stride i j 1 0 = (↑(720*(∑ t ∈ Ico i j,g t) : ℕ):ℤ) := by
    rw [←grid_eq h.pos (h.series i j hc)]
    simp only [zero_mul,add_zero,mul_one,h.clear,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,←mul_sum]
    ring
  rw [leaf,he,Int.toNat_natCast,mul_one,Nat.mul_div_cancel_left _ (by decide)]

theorem split_one {ks : List ℕ} (h : P.Sound g) (hh : P.splitSum j 1 0 1 i ks=some c) :
    c = ∑ t ∈ Ico i j,g t := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i; cases hh; simp
    split at hh
    · cases hh;exact leaf_one h ‹_›
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i; cases hh; simp
    split at hh
    · cases hh;exact leaf_one h ‹_›
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le,leaf_one h hk,ih hb]
      contradiction
    exact ih hh

theorem prefix_one (h : P.Sound g) (hh : P.constantSum 0 j 1=some c) :
    c = ∑ t ∈ range j,g t := by
  rw [range_eq_Ico]
  exact split_one h hh
end RowPlan

structure Panel where
  lo : ℕ
  hi : ℕ
  strip : ℕ
  labels : ℕ
  size : ℕ

namespace Panel
def rebate (l : ℕ) (q : Panel) :=
  (q.hi-q.lo)*(q.labels+1)*q.size/(l+1)

def total (l : ℕ) : List Panel → ℕ
  | [] => 0
  | q :: qs => rebate l q + total l qs

def surplus (l : ℕ) : List Panel → ℕ
  | [] => 0
  | q :: qs => (q.hi-q.lo)*(l-q.labels) + surplus l qs

def ordered (P : RowPlan) (test : ℕ → ℕ → ℕ → Bool) (w l x : ℕ) : ℕ → List Panel → Bool
  | _, [] => true
  | s, q::qs =>
    decide (s≤q.lo ∧ q.lo≤q.hi ∧ q.hi≤x ∧ q.labels≤l ∧ q.strip≤w ∧
      P.constantSum 0 (q.strip+1) 1=some q.size) &&
    test q.labels q.strip q.lo && ordered P test w l x q.hi qs

def check (P : RowPlan) (test : ℕ → ℕ → ℕ → Bool) (w l x start : ℕ) : List Panel → Bool
  | [] => true
  | q::qs =>
    decide (q.lo≤x ∧ (l+1)*start ≤ (l+1)*q.lo+surplus l (q::qs)) &&
      ordered P test w l x q.lo (q::qs)

def Gift (g : ℕ → ℕ) (eligible : ℕ → ℕ → ℕ → Prop) (w l x start m : ℕ) :=
  ∀ S : ℕ, ∃ delta : ℕ → ℕ,
    (l+1)*m+(l+1)*(start*S) ≤ ∑ r∈range x,delta r ∧
    ∀ r,delta r≠0 → r<x ∧ (delta r=(l+1)*S ∨
      ∃ j≤l,∃ t≤w,eligible j t r ∧ delta r=(j+1)*(∑ i∈range (t+1),g i)+(l-j)*S)

theorem ordered_sound {test : ℕ → ℕ → ℕ → Bool} {eligible : ℕ → ℕ → ℕ → Prop} {qs : List Panel}
    (hP : P.Sound g) (he : ∀ j t r, test j t r=true → ∀ s, r≤s → eligible j t s)
    (hh : ordered P test w l x start qs=true) (S : ℕ) :
    ∃ delta : ℕ → ℕ,(l+1)*total l qs+surplus l qs*S ≤ ∑ r∈range x,delta r ∧
      ∀ r,delta r≠0 → start≤r ∧ r<x ∧
        ∃ j≤l,∃ t≤w,eligible j t r ∧ delta r=(j+1)*(∑ i∈range (t+1),g i)+(l-j)*S := by
  induction qs generalizing start with
  | nil =>
    exact ⟨fun _ => 0,by simp [total,surplus],fun r h => False.elim (h rfl)⟩
  | cons q qs ih =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨ha,hb,hc,hl,hw,hs⟩,ht⟩,h⟩ := hh
    obtain ⟨delta,hd,hδ⟩ := ih h
    let val := (q.labels+1)*q.size+(l-q.labels)*S
    let cut := fun r : ℕ => if r ∈ Ico q.lo q.hi then val else 0
    refine ⟨fun r => cut r + delta r,?_,?_⟩
    · have hsub : Ico q.lo q.hi ⊆ range x :=
        fun _ hr => mem_range.mpr ((mem_Ico.mp hr).2.trans_le hc)
      have hsum : (∑ r∈range x,cut r) = (q.hi-q.lo)*val := by
        unfold cut
        rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,sum_const,smul_eq_mul,Nat.card_Ico]
      rw [total,surplus,Nat.mul_add (l+1),Nat.add_mul ((q.hi-q.lo)*(l-q.labels)),sum_add_distrib,hsum,add_add_add_comm]
      refine Nat.add_le_add ?_ hd
      unfold val
      rw [Nat.mul_add (q.hi-q.lo),←Nat.mul_assoc (q.hi-q.lo) (l-q.labels)]
      refine Nat.add_le_add_right ?_ _
      rw [rebate,Nat.mul_comm (l+1),←Nat.mul_assoc]
      exact Nat.div_mul_le_self _ _
    · intro r hr
      dsimp only at hr ⊢
      by_cases ht' : r ∈ Ico q.lo q.hi
      · obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht'
        have hzero : delta r = 0 := by
          by_contra hn
          exact h₂.not_ge (hδ r hn).1
        refine ⟨ha.trans h₁,h₂.trans_le hc,q.labels,hl,q.strip,hw,he _ _ _ ht _ h₁,?_⟩
        unfold cut val
        rw [ite_eq_left ht',hzero,add_zero,RowPlan.prefix_one hP hs]
      have he' : cut r=0 := ite_eq_right ht'
      rw [he',zero_add] at hr ⊢
      obtain ⟨hi,hx,rest⟩ := hδ r hr
      exact ⟨ha.trans (hb.trans hi),hx,rest⟩

theorem check_sound {test : ℕ → ℕ → ℕ → Bool} {eligible : ℕ → ℕ → ℕ → Prop} {qs : List Panel}
    (hP : P.Sound g) (he : ∀ j t r, test j t r=true → ∀ s, r≤s → eligible j t s)
    (hh : check P test w l x start qs=true) (hx : start≤x) :
    Gift g eligible w l x start (total l qs) := by
  obtain ⟨beg,hb,hcredit,ho⟩ : ∃ beg, beg≤x ∧ (l+1)*start ≤ (l+1)*beg+surplus l qs ∧
      ordered P test w l x beg qs=true := by
    cases qs with
    | nil => exact ⟨start,hx,Nat.le_add_right ..,rfl⟩
    | cons q qs =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨q.lo,hh.1.1,hh.1.2,hh.2⟩
  intro S
  obtain ⟨delta,hd,hδ⟩ := ordered_sound hP he ho S
  let base := fun r : ℕ => if r<beg then (l+1)*S else 0
  refine ⟨fun r => delta r + base r,?_,?_⟩
  · have hfilter : (range x).filter (fun r => r<beg) = range beg := by
      ext r
      simp only [mem_filter,mem_range]
      exact ⟨And.right,fun hr => ⟨hr.trans_le hb,hr⟩⟩
    have hs : ∑ r∈range x,base r=(l+1)*beg*S := by
      unfold base
      rw [←sum_filter,hfilter,sum_const,smul_eq_mul,card_range]
      ring
    rw [sum_add_distrib,hs]
    have ht := Nat.mul_le_mul_right S hcredit
    rw [Nat.add_mul ((l+1)*beg),Nat.mul_assoc (l+1) start] at ht
    omega
  · intro r hr
    dsimp only at hr ⊢
    by_cases hi : r<beg
    · have hz : delta r=0 := by
        by_contra hn
        exact hi.not_ge (hδ r hn).1
      exact ⟨hi.trans_le hb,Or.inl (by rw [hz,zero_add]; exact ite_eq_left hi)⟩
    have he' : base r=0 := ite_eq_right hi
    rw [he',add_zero] at hr ⊢
    exact ⟨(hδ r hr).2.1,Or.inr (hδ r hr).2.2⟩
end Panel
end Aster71.Swell
end

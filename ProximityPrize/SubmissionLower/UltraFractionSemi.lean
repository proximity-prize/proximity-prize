import ProximityPrize.SubmissionLower.UltraFractionMixed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators ENat
noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
namespace Rect
namespace Ladder
open Absolute Tower
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K} {F : P1.FamilyAt 178827 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}


def nextCandidate (ss tt n v : ℕ) : ℕ :=
  if tt*n < ss*v then ss*v else ss*v+tt*((tt*n-ss*v)/tt+1)

def nextCandidates (ss tt n : ℕ) : Finset ℕ :=
  (Finset.range (min (max tt 1) (tt*n/ss+2))).image (nextCandidate ss tt n)

lemma nextCandidates_nonempty (ss tt n : ℕ) : (nextCandidates ss tt n).Nonempty :=
  ⟨nextCandidate ss tt n 0,Finset.mem_image.mpr ⟨0,by simp, rfl⟩⟩

def nextCost (ss tt n : ℕ) : ℕ :=
  (nextCandidates ss tt n).min' (nextCandidates_nonempty ss tt n)

lemma nextCandidate_pos (htt : 0 < tt) (v : ℕ) :
    tt*n < nextCandidate ss tt n v := by
  unfold nextCandidate
  split
  · assumption
  · have hl : tt*n-ss*v < ((tt*n-ss*v)/tt+1)*tt :=
      (Nat.div_lt_iff_lt_mul htt).mp (by omega)
    rw [Nat.mul_comm _ tt] at hl
    omega

lemma nextCandidate_rep (v : ℕ) : ∃ u : ℕ, nextCandidate ss tt n v = ss*v+tt*u := by
  unfold nextCandidate
  split
  · exact ⟨0,by simp⟩
  · exact ⟨_,rfl⟩

lemma nextCandidate_le (htt : 0 < tt) {v u : ℕ} (h : tt*n < ss*v+tt*u) :
    nextCandidate ss tt n v ≤ ss*v+tt*u := by
  unfold nextCandidate
  split
  · omega
  · have hu : (tt*n-ss*v)/tt < u := (Nat.div_lt_iff_lt_mul htt).mpr (by
      have hh : tt*n-ss*v < tt*u := by omega
      simpa only [Nat.mul_comm u tt] using hh)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma nextCost_le_candidate (htt : 0 < tt) {v : ℕ} (hv : v < tt) (hv' : v < tt*n/ss+2) :
    nextCost ss tt n ≤ nextCandidate ss tt n v :=
  Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨v,Finset.mem_range.mpr (lt_min (hv.trans_le (le_max_left _ _)) hv'),rfl⟩)

lemma nextCost_spec (htt : 0 < tt) :
    ∃ v u : ℕ, nextCost ss tt n = ss*v+tt*u ∧ tt*n < nextCost ss tt n := by
  have hm := Finset.min'_mem (nextCandidates ss tt n) (nextCandidates_nonempty ss tt n)
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hm
  obtain ⟨u,hu⟩ := nextCandidate_rep (ss:=ss) (tt:=tt) (n:=n) v
  change nextCandidate ss tt n v = nextCost ss tt n at hv
  exact ⟨v,u,hv.symm.trans hu,by rw [←hv]; exact nextCandidate_pos htt v⟩

lemma nextCost_upper (htt : 0 < tt) : nextCost ss tt n ≤ tt*(n+1) := by
  have h := nextCost_le_candidate (ss:=ss) (n:=n) htt (v:=0) htt (by positivity)
  have h' : tt*n < ss*0+tt*(n+1) := by simp [Nat.mul_succ]; omega
  exact h.trans (by simpa using nextCandidate_le htt h')

lemma nextCost_le (htt : 0 < tt) (hss : tt ≤ ss) {v u : ℕ} (h : tt*n < ss*v+tt*u) :
    nextCost ss tt n ≤ ss*v+tt*u := by
  have he : ss*v+tt*u = ss*(v%tt)+tt*(ss*(v/tt)+u) := by
    conv_lhs => rw [←Nat.mod_add_div v tt]
    ring
  rw [he] at h ⊢
  by_cases hv : v%tt < tt*n/ss+2
  · exact (nextCost_le_candidate htt (Nat.mod_lt _ htt) hv).trans (nextCandidate_le htt h)
  · have hsp : 0 < ss := htt.trans_le hss
    have hl : tt*n < (tt*n/ss+1)*ss := (Nat.div_lt_iff_lt_mul hsp).mp (by omega)
    rw [Nat.mul_comm _ ss] at hl
    have hle := Nat.mul_le_mul_left ss (show tt*n/ss+2 ≤ v%tt by omega)
    rw [show tt*n/ss+2 = (tt*n/ss+1)+1 by omega,Nat.mul_succ] at hle
    apply (nextCost_upper htt).trans
    rw [Nat.mul_succ]
    omega

lemma cost_lt_next (htt : 0 < tt) (hss : tt ≤ ss) {v u : ℕ}
    (h : ss*v+tt*u < nextCost ss tt n) : ss*v+tt*u ≤ tt*n := by
  by_contra! h'
  exact (Nat.not_le_of_gt h) (nextCost_le htt hss h')


def semiGap (ss tt n k : ℕ) : ℕ := nextCost ss tt (n-k)

lemma semiGap_pos (htt : 0 < tt) (_hss : tt ≤ ss) : 0 < semiGap ss tt n k := by
  obtain ⟨_,_,_,h⟩ := nextCost_spec (ss:=ss) (tt:=tt) (n:=n-k) htt
  exact (Nat.zero_le _).trans_lt h

lemma semiGap_le (htt : 0 < tt) (hmax : n < 4000) : semiGap ss tt n k ≤ tt*4000 :=
  (nextCost_upper htt).trans (Nat.mul_le_mul_left _ (by omega))

lemma semiGap_mono {n' k' : ℕ} (htt : 0 < tt) (hss : tt ≤ ss) (h : n-k≤n'-k') :
    semiGap ss tt n k ≤ semiGap ss tt n' k' := by
  obtain ⟨v,u,he,hh⟩ := nextCost_spec (ss:=ss) (tt:=tt) (n:=n'-k') htt
  unfold semiGap
  rw [he] at hh ⊢
  apply nextCost_le htt hss
  exact (Nat.mul_le_mul_left _ h).trans_lt hh

lemma mixedCost_rep {ops : List (Op × ℕ)} (hops : ∀ o ∈ ops, OpBudget ss tt o) :
    ∃ v u : ℕ, mixedCost ops = ss*v+tt*u := by
  induction ops with
  | nil => exact ⟨0,0,by simp [mixedCost]⟩
  | cons o ops ih =>
    obtain ⟨v,u,h⟩ := ih (fun o ho => hops o (by simp [ho]))
    have ho := hops o (by simp)
    cases ho with
    | scalar hd => exact ⟨v+1,u,by simp only [mixedCost,List.map_cons,List.sum_cons] at h ⊢; rw [h]; ring⟩
    | label i hi => exact ⟨v,u+1,by simp only [mixedCost,List.map_cons,List.sum_cons] at h ⊢; rw [h]; ring⟩
def AtSemi (I : Layer (liftIdeal W)) (R₀ : Ramp) (ss tt n : ℕ) :=
  ∀ {l k : ℕ} {f : Poly5}, f ∈ R₀.floor k → k ≤ n →
    ∀ ops : List (Op × ℕ), (∀ o ∈ ops, OpBudget ss tt o) →
      mixedCost ops+l ≤ semiGap ss tt n k → pack BaseField (mixedAction ops f) ∈ I.part l

lemma AtSemi.start (hp : (liftIdeal W).IsPrime) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hss : tt ≤ ss) (hn : n ≤ m) (hb : baseOf (R₀.floor n) W) : AtSemi (W:=W) (start hp) R₀ ss tt n := by
  intro l k f hf hk ops hops hbudget
  by_cases hz : l=0
  · rw [hz,(Tower.start hp).zero];exact Submodule.mem_top
  obtain ⟨v,u,hcost⟩ := mixedCost_rep hops
  have hbound : mixedCost ops ≤ tt*(n-k) := by
    rw [hcost]
    apply cost_lt_next htt hss
    unfold semiGap at hbudget
    omega
  have h1 := hy hk hn hf ops hops hbound
  simp only [Tower.start,ite_eq_right hz]
  exact mem_pack.mpr (hb _ h1)

lemma AtSemi.push {I : Layer (liftIdeal W)} {D : Op} {c : ℕ}
    (ha : AtSemi (W:=W) I R₀ ss tt n) (hd : OpBudget ss tt (D,c)) :
    AtSemi (W:=W) (Tower.push I D c) R₀ ss tt n := by
  intro l k f hf hk ops hops hbudget
  apply push_iff.mpr
  intro j
  by_cases hz : l-c*j=0
  · rw [hz,I.zero];exact Submodule.mem_top
  have hs : ∀ o ∈ ops++List.replicate j (D,c), OpBudget ss tt o := by
    intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact hops o h
    have he := List.eq_of_mem_replicate h
    simpa [he] using hd
  have he := ha hf hk (ops++List.replicate j (D,c)) hs
    (l:=l-c*j) (by rw [mixedCost_append,mixedCost_replicate];omega)
  rw [mixedAction_append,mixedAction_replicate,act_repeat] at he
  exact he

lemma AtSemi.obtain {I : Layer (liftIdeal W)} (ha : AtSemi (W:=W) I R₀ ss tt n)
    (hf : f ∈ R₀.floor k) (hk : k ≤ n) :
    pack BaseField f ∈ I.part (semiGap ss tt n k) := by
  exact ha hf hk [] (by simp) (by simp [mixedCost])


end Ladder
end Rect
end
end Koala7054

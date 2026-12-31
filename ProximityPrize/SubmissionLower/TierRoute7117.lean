import ProximityPrize.SubmissionLower.PrefixRoute7117
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate


def Bin.doneTier (M k u : ℕ) (r : Bin) : Bool :=
  r.check && (if u = M then r.finish M else r.finishPrefix M k u)
def Bin.nextTier (r t : Bin) : Bool :=
  r.check && decide (r.hi = t.lo ∧ r.gap ≤ t.gap ∧ r.stop ≤ t.stop)

inductive TierRoute (M k u : ℕ) : Bin → List Bin → Prop where
  | last (r : Bin) (h : r.doneTier M k u = true) : TierRoute M k u r []
  | step (r t : Bin) (l : List Bin) (h : r.nextTier t = true) (tail : TierRoute M k u t l) :
      TierRoute M k u r (t::l)

variable {M k u : ℕ} {L : Layers (value M)} {r t : Bin} {l : List Bin}

theorem rejectTier (h : r.doneTier M k u = true) (bound : u ≠ M → PrefixAtMost L k u)
    (hw : Witness L r) : False := by
  simp only [Bin.doneTier,Bool.and_eq_true] at h
  by_cases e : u = M
  · have a : r.finish M = true := by simpa only [e, if_true] using h.2
    simp only [Bin.finish,Bool.and_eq_true,decide_eq_true_eq] at a
    exact (Bin.pay a.1 hw).cap (by decide) a.2
  exact rejectPrefix (by simpa only [if_neg e] using h.2) (bound e) hw

theorem TierRoute.select {A : Bin → ℕ → Prop} {fees : ℕ → ℕ → Prop}
    (h : TierRoute M k u r l) (bound : u ≠ M → PrefixAtMost L k u)
    (test : ∀ i ∈ r::l, A i i.hi → Witness L i)
    (priced : ∀ i ∈ r::l, Ticketed L fees i.gap)
    (init : A r r.lo) :
    ∃ i ∈ r::l, ∃ j ∈ r::l, i.check = true ∧ j.check = true ∧
      i.gap ≤ j.gap ∧ i.stop ≤ j.stop ∧ (i = j ∨ i.hi = j.lo) ∧ A i i.lo ∧ Ticketed L fees j.gap ∧ ¬A j i.hi := by
  induction h with
  | last i h =>
    have hc := (Bool.and_eq_true _ _).mp h
    exact ⟨i,by simp,i,by simp,hc.1,hc.1,le_rfl,le_rfl,Or.inl rfl,init,priced i (by simp),
      fun q => rejectTier h bound (test i (by simp) q)⟩
  | step i j l h tail ih =>
    have h' := h
    simp only [Bin.nextTier,Bool.and_eq_true,decide_eq_true_eq] at h'
    by_cases ha : A i i.hi
    · have pay := priced j (by simp)
      by_cases hb : A j i.hi
      · rw [h'.2.1] at hb
        obtain ⟨a,ha,b,hb',hh⟩ := ih (fun a h => test a (List.mem_cons_of_mem _ h))
          (fun a h => priced a (List.mem_cons_of_mem _ h)) hb
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
      have hc : j.check = true := by
        cases tail with
        | last _ hu => exact ((Bool.and_eq_true _ _).mp hu).1
        | step _ _ _ hu _ => exact ((Bool.and_eq_true _ _).mp hu).1
      exact ⟨i,by simp,j,by simp,h'.1,hc,h'.2.2.1,h'.2.2.2,Or.inr h'.2.1,init,pay,hb⟩
    exact ⟨i,by simp,i,by simp,h'.1,h'.1,le_rfl,le_rfl,Or.inl rfl,init,priced i (by simp),ha⟩
end Iris71.Certificate.Corridor

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate (rat rat_nonneg)
open Iris71.Certificate.Corridor
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {rows : Layers (value M)}
variable {r : Bin} {l : List Bin}
theorem locateTier {fees : ℕ → ℕ → Prop} {k u : ℕ} (hz : r.lo = 0) (first : ∀ i ∈ r::l, Ticketed rows fees i.gap) (rt : TierRoute M k u r l)
    (bound : u ≠ M → PrefixAtMost rows k u)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    ∃ i j, Located N C rows fees (r::l) i j := by
  have all (a : Bin) (ha : a ∈ r::l) : a.check = true := by
    clear first hz
    induction rt with
    | last u ht =>
      obtain rfl := List.mem_singleton.mp ha
      exact ((Bool.and_eq_true _ _).mp ht).1
    | step u v l ht _ ih =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ((Bool.and_eq_true _ _).mp ht).1
      exact ih ha
  have init : Active N C rows r r.lo := by
    obtain ⟨hs,hc,_⟩ := clock_range (all r (by simp))
    have hl := hz
    unfold Active
    rw [hl,show rat 200 0 = 0 by norm_num [rat]]
    exact EitherPane.empty hs hc (Dual.val_nn _)
  obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := rt.select (A:=Active N C rows)
    (fees:=fees) bound (fun a ha q => q.witness (all a ha) hL hR)
    first init
  exact ⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
end Iris71.Geo
end


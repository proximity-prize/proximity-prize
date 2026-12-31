import ProximityPrize.SubmissionLower.ReserveLocate
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate

def PrefixAtMost {M : ℕ} (L : Layers (value M)) (k u : ℕ) : Prop :=
  (∑ i ∈ range L.n, min (k:ℚ) (1024*L.R i)) ≤ (1024*value u)*L.scale

def Bin.finishPrefix (M k u : ℕ) (r : Bin) : Bool :=
  r.check && decide (k ≤ 1024 ∧
    (diff r.widths 0 1024 < 1024*M ∨ diff r.widths k 1024 + 1024*u < 1024*M))

inductive PrefixRoute (M k u : ℕ) : Bin → List Bin → Prop where
  | last (r : Bin) (h : r.finishPrefix M k u = true) : PrefixRoute M k u r []
  | step (r t : Bin) (l : List Bin) (h : r.follow M t = true) (tail : PrefixRoute M k u t l) :
      PrefixRoute M k u r (t::l)

variable {M k u : ℕ} {L : Layers (value M)} {r t : Bin} {l : List Bin}

theorem rejectPrefix (h : r.finishPrefix M k u = true) (bound : PrefixAtMost L k u)
    (hw : Witness L r) : False := by
  simp only [Bin.finishPrefix,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hc,hk,ht|ht⟩
  · exact (Bin.pay hc hw).cap (by decide) ht
  have hv := clippedMass (rat_nonneg _ _) (by decide) hk (Bin.pay hc hw)
  have hle := le_of_mul_le_mul_right (hv.trans bound) L.pos
  have hh : (diff r.widths k 1024:ℚ) + 1024*u < 1024*(M:ℚ) := by exact_mod_cast ht
  unfold value rat at hle
  norm_num at hle
  linarith only [hle,hh]

theorem PrefixRoute.select {A : Bin → ℕ → Prop} {fees : ℕ → ℕ → Prop}
    (h : PrefixRoute M k u r l) (bound : PrefixAtMost L k u)
    (test : ∀ i ∈ r::l, A i i.hi → Witness L i)
    (priced : ∀ i ∈ r::l, 0 < i.k → fees i.k i.fee)
    (init : A r r.lo) (hi : Ticketed L fees r.gap) :
    ∃ i ∈ r::l, ∃ j ∈ r::l, i.check = true ∧ j.check = true ∧
      i.gap ≤ j.gap ∧ i.stop ≤ j.stop ∧ (i = j ∨ i.hi = j.lo) ∧ A i i.lo ∧ Ticketed L fees j.gap ∧ ¬A j i.hi := by
  induction h with
  | last i h =>
    have hc := (Bool.and_eq_true _ _).mp h
    exact ⟨i,by simp,i,by simp,hc.1,hc.1,le_rfl,le_rfl,Or.inl rfl,init,hi,
      fun q => rejectPrefix h bound (test i (by simp) q)⟩
  | step i j l h tail ih =>
    have h' := h
    simp only [Bin.follow,Bool.and_eq_true,decide_eq_true_eq] at h'
    by_cases ha : A i i.hi
    · have pay : Ticketed L fees j.gap := by
        rcases advance h (test i (by simp) ha) with he|⟨hk,_,hz⟩
        · rwa [←he]
        exact ⟨_,_,priced i (by simp) hk,hz⟩
      by_cases hb : A j i.hi
      · rw [h'.2.1] at hb
        obtain ⟨a,ha,b,hb',hh⟩ := ih (fun a h => test a (List.mem_cons_of_mem _ h))
          (fun a h => priced a (List.mem_cons_of_mem _ h)) hb pay
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
      have hc : j.check = true := by
        cases tail with
        | last _ hu => exact ((Bool.and_eq_true _ _).mp hu).1
        | step _ _ _ hu _ => exact ((Bool.and_eq_true _ _).mp hu).1
      exact ⟨i,by simp,j,by simp,h'.1,hc,h'.2.2.1,h'.2.2.2.1,Or.inr h'.2.1,init,pay,hb⟩
    exact ⟨i,by simp,i,by simp,h'.1,h'.1,le_rfl,le_rfl,Or.inl rfl,init,hi,ha⟩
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
theorem locatePrefix {f k u : ℕ} (hz : r.lo = 0) (first : Ticketed rows (Prices f (r::l)) r.gap) (rt : PrefixRoute M k u r l)
    (bound : PrefixAtMost rows k u)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    ∃ i j, Located N C rows (Prices f (r::l)) (r::l) i j := by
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
    (fees:=Prices f (r::l)) bound (fun a ha q => q.witness (all a ha) hL hR)
    (fun a ha hk => Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
    first
  exact ⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
end Iris71.Geo
end

namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate

theorem PrefixAtMost.ofRefusal {M u : ℕ} {L : Layers (value M)} (hu : 53775 ≤ u)
    (h : ¬ Reserve L 256 (u-53775) 0) : PrefixAtMost L 256 u := by
  have e : ((256:ℕ):ℚ)*value (0+215100)+1024*value (u-53775) = 1024*value u := by
    unfold value rat
    rw [Nat.cast_sub hu]
    norm_num
    ring
  unfold Reserve at h
  rw [e] at h
  exact (lt_of_not_ge h).le
end Iris71.Certificate.Corridor

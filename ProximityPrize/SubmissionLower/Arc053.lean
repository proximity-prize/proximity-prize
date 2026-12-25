import ProximityPrize.SubmissionLower.Arc049
import ProximityPrize.SubmissionLower.Arc050
import ProximityPrize.SubmissionLower.Arc051
import ProximityPrize.SubmissionLower.Arc052
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv

def due (u : ℕ) := if u = 3 then millionBillion 10 else millionBillion 48

theorem early {b u : ℕ} (hl : 3 ≤ u) (hu : u ≤ 4) (hb : b ≤ 24) :
    graphI b u (due u) true ∨ Contact.GridCertificate 131996 b u (primary.price u) := by
  interval_cases u
  · by_cases h : b ≤ 13
    · left; interval_cases b <;> decide +kernel
    right; interval_cases b
    · exact box3_14
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
  · by_cases h : b ≤ 16
    · left; interval_cases b <;> decide +kernel
    right; interval_cases b
    · exact box4_17
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24

def nextTry (u : ℕ) : Trial := if u = 3 then afterThree else afterFour
def lastTry (u v : ℕ) : Trial := if u + v ≤ 7 then lastLow else lastHigh

theorem next_checked (u : ℕ) : (nextTry u).Checked := by
  unfold nextTry; split
  · exact Pass49.afterThree_checked
  · exact Pass50.afterFour_checked

theorem last_checked (u v : ℕ) : (lastTry u v).Checked := by
  unfold lastTry; split
  · exact Pass51.lastLow_checked
  · exact Pass52.lastHigh_checked

theorem low_ok : limits lastLow (fun e i => decide (graphI e i (lastLow.price i) true)) = true := by decide +kernel
theorem high_ok : limits lastHigh (fun e i => decide (graphI e i (lastHigh.price i) true)) = true := by decide +kernel

theorem stopped {W : Trial} {b t : ℕ}
    (hl : limits W (fun e i => decide (graphI e i (W.price i) true)) = true)
    (h : possible W b t) : GraphStop b t (W.price t) true :=
  graph_sound (of_decide_eq_true (limits_sound hl h))

theorem last_stop {b t u v : ℕ} (h : possible (lastTry u v) b t) :
    GraphStop b t ((lastTry u v).price t) true := by
  apply stopped _ h
  unfold lastTry
  split
  · exact low_ok
  · exact high_ok

def retryI (b u : ℕ) :=
  let W := nextTry u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    due u + 201 + W.price (85-u) < target) &&
  limits W (fun e v =>
    let V := lastTry u v
    decide (graphI e v (W.price v) true ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
       due u + due v + 201 + V.price (85-u-v) < target ∧
       e≤24 ∧ (v≤4 ∨ primary.price v ≤ due v))))

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 12 ≤ b := by omega
    have hb : b ≤ 13 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 6 ≤ b := by omega
    have hb : b ≤ 16 := by omega
    interval_cases b <;> decide +kernel
end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {ρ : K →+* k} {fam : Family} {R H : MvPolynomial Coord (Polynomial k)} {n : ℕ}

local notation "jets" => fieldJet E ρ fam
theorem early_bound (src : Source ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 24) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  have he : (hits fam jets H).card ≤ primary.price (Raw.index H) :=
    le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl (fun _ hz => fam.degree hz))
  exact he.trans (by
    have hh := h.full.low
    generalize Raw.index H = i at hu hh ⊢
    interval_cases i <;> decide +kernel)

theorem beyond_four (src : Source ρ fam R E)
    (h : First fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 24 := by unfold garden at hg;omega
  have hn := early_bound src h.toRich hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hd := h.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 201) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed (next_checked _) hd
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  rcases ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,hb',hs⟩
  · exact h'.reject q src.seed (graph_sound he)
  have hm : (hits fam jets G).card ≤ due (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact early_bound src h' hq hb'
    exact (h.choice hu G h'.toAtom (by omega)).trans (hs.resolve_left hq)
  have hp := hG.reserve q.toSetup h.toRich h' hd₁ hd₂ hf₁.sound hf₂.sound
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h.toRich hn hm fee
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (last_checked _ _) hp
  exact hq.reject q src.seed (last_stop (hq.possible src.seed hq'))

end Aster71.Contact
end
end

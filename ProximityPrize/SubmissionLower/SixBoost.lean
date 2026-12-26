import ProximityPrize.SubmissionLower.SixResidual
import ProximityPrize.SubmissionLower.PayBlock21
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
section
/-! Use a lower tariff only if the complementary polynomial has large index.
The same small list of exceptions works with either tariff. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

def sixBudget : ℕ := 176150000000000000

private def smallCheck (e v : ℕ) :=
  let bill := sixBudget+209+lastOf7.price (84-v)
  decide (lastOf7.r ≤ 16+e ∧ lastOf7.t ≤ 6+v ∧
    Ahead e v (leanSix.price v) lastOf7.z ∧ bill < target ∧ graphI e v (target-bill-1) true)

private theorem smallChecked : limits pay23 smallCheck = true := by decide +kernel

theorem Rich.residual_six (h : Rich f y R D (income 16 6))
    (g : Concrete k f y) (hr : Seed f y R)
    (hb : D.totalDegree = 16) (hi : index D = 6)
    (hn : (hits f y D).card ≤ sixBudget) :
    ∃ H, Excess f y R D H leanSix ∧ Rich f y R H (leanSix.price (index H)) ∧
       H.totalDegree ≤ pay23.limit (index H) := by
  rcases le_or_gt 84 (index R) with ht|ht
  · have hc : (hits f y D).card+209+leanSix.price (90-index D) < target := by
      rw [hi]
      exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _)
        (by decide +kernel)
    have hd : Reserve f y R D leanSix := h.reserve g.toSetup
      (by rw [hb]; decide) (by rw [hi]; decide)
      (Ahead.sound (by rw [hb,hi]; decide +kernel))
    obtain ⟨H,hH⟩ := hr.retry g.toSetup h.divides hc
    exact ⟨H,hH,(hH.focus g hr PassleanSix.valid hd).1,hH.trim g hr hd hb hi ht⟩
  have hc : (hits f y D).card+209+pay23.price (index R-index D) < target := by
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right hn _)
      (pay23.price_mono (show index R-index D ≤ 77 by omega))) (by decide +kernel)
  have hd : Reserve f y R D pay23 := h.reserve g.toSetup
    (by rw [hb]; decide) (by rw [hi]; decide)
    (Ahead.sound (by rw [hb,hi]; decide +kernel))
  obtain ⟨H,hH⟩ := hr.again g.toSetup h.divides hc
  obtain ⟨hf,hl⟩ := hH.focus g hr Passpay23.valid hd
  have hp : leanSix.price (index H) ≤ pay23.price (index H) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : leanSix.c ≤ pay23.c))
  exact ⟨H,⟨hH.toAtom,hH.joint,hp.trans_lt hH.large⟩,
    ⟨hf.toAtom,hf.full,hp.trans_lt hf.large⟩,hl⟩

theorem Rich.boost_six (h : Rich f y R D (income D.totalDegree (index D)))
    (g : Concrete k f y) (hr : Seed f y R)
    (hb : D.totalDegree = 16) (hi : index D = 6) :
    sixBudget < (hits f y D).card := by
  rw [hb,hi] at h
  by_contra! hn
  obtain ⟨H,hH,hf,hl⟩ := h.residual_six g hr hb hi hn
  have hok := limits_sound smallChecked (hf.possible hr hl)
  unfold smallCheck at hok
  obtain ⟨hd,hu,ha,he,hc⟩ := of_decide_eq_true hok
  have ha' : Ahead D.totalDegree (index D) (income 16 6) lastOf7.z := by
    rw [hb,hi]
    decide +kernel
  have hp : Reserve f y R (D*H) lastOf7 :=
    hH.reserve g.toSetup h hf (by rw [hb]; exact hd)
      (by rw [hi]; exact hu) ha'.sound ha.sound
  have hm := hf.graph g hr (graph_sound hc) (fun _ => rfl)
  have ht : sixBudget + (target-(sixBudget+209+lastOf7.price (84-index H))-1) + 209 +
      lastOf7.price (90-index D-index H) < target := by
    rw [hi]
    change sixBudget + (target-(sixBudget+209+lastOf7.price (84-index H))-1) + 209 +
      lastOf7.price (84-index H) < target
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_two g.toSetup hH h hn hm ht
  obtain ⟨hf',hl'⟩ := hQ.focus g hr PasslastOf7.valid hp
  have hz : limits lastOf7 (fun _ _ => false) = true := by decide +kernel
  exact Bool.false_ne_true (limits_sound hz (hf'.possible hr hl'))

end Aster71.Raw
end
end

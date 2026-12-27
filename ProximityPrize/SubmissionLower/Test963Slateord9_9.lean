-- WideJoin
import ProximityPrize.SubmissionLower.Test963BevelCards
import ProximityPrize.SubmissionLower.Test963Slateord9_5
import ProximityPrize.SubmissionLower.Test963PayBlock13
import ProximityPrize.SubmissionLower.Test963PayBlock16
import ProximityPrize.SubmissionLower.Test963PayBlock17
import ProximityPrize.SubmissionLower.Test963PayBlock18
import ProximityPrize.SubmissionLower.Test963PayBlock19
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {A U M L : ℕ}

theorem TwinPlan.onInlet (src : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132042) (s : TwinPlan H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178373 ≤ altitude 132042 H
  · exact False.elim (s.tall.sound.not_ge (Inlet.tall_cost h src ht le_rfl fit).le)
  obtain ⟨a,w,m,e,M,p,q,δ,hm,hg,hb,hM⟩ :=
    s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  rcases hm.cover h.toAtom hμ IRSProfile.card_index hg with
    ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
  · exfalso
    obtain ⟨table⟩ := src.table
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
    refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs hc hμ he h₁ h₂ hh
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hf : altitude 132042 (H*F) < M*178373 := by
    rw [altitude_mul hH h0]
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H*F) := by
    intro i
    rw [map_mul]
    exact (pow_dvd_pow _ (show M≤μ i+(M-μ i) by omega)).trans
      (by rw [pow_add];exact mul_dvd_mul (hμ i).divides (hg i))
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hf (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46331) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hf) had

theorem trimmed_rich (g : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H)))
    (hp : TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 186 80)
    (ha : pay59.r ≤ H.totalDegree ∧ pay59.t ≤ Raw.index H ∧
      Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) pay59.z ∧
      income H.totalDegree (Raw.index H) + 220 + pay59.price 80 < target) :
    Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
  obtain ⟨q⟩ := g.table
  obtain ⟨F,hF,h₁,h₂⟩ := hp.onInlet g h g.small
  obtain ⟨h₃,h₄,h₅,h₆⟩ := ha
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hx : (H*F).totalDegree ≤ 186+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero (right_ne_zero_of_mul hF.ne),add_comm]
    exact Nat.add_le_add_right h₁ _
  have hy : Raw.index (H*F) ≤ 80+Raw.index H := by
    rw [index_mul h.prime.ne_zero (right_ne_zero_of_mul hF.ne),add_comm]
    exact Nat.add_le_add_right h₂ _
  have h₀ : H ∣ H*F := dvd_mul_right _ _
  have hd : Reserve fam jets (H*F) H pay59 :=
    ⟨h₀,(h.reserve q.toSetup h₃ h₄ h₅.sound).prior⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h₀ hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 220) _) h₆)
  obtain ⟨hs,hk⟩ := hG.focus_trim q hF Passpay59.valid hx hy hd
  have stop : limits pay59 (fun e v => decide (graphI e v (pay59.price v) true)) = true :=
    by decide +kernel
  exact hs.reject q hF (graph_sound (of_decide_eq_true (limits_sound stop (hs.possible hF hk))))

namespace Inlet
def extended (b u : ℕ) : Prop :=
  (u=7 ∧ 24≤b ∧ b≤24) ∨
  (u=8 ∧ 25≤b ∧ b≤26) ∨
  (u=9 ∧ 26≤b ∧ b≤28) ∨
  (u=10 ∧ 4≤b ∧ b≤5) ∨
  (u=10 ∧ 24≤b ∧ b≤26) ∨
  (u=11 ∧ 7≤b ∧ b≤14) ∨
  (u=11 ∧ 18≤b ∧ b≤21) ∨
  (u=12 ∧ 14≤b ∧ b≤15)

theorem extended_core (h : extended b u) : core b u ∧ u ≠ 5 ∧ u ≤ 12 := by
  unfold extended at h
  refine ⟨⟨Or.inr ?_, ?_⟩,?_,?_⟩ <;> omega

def directFund (b u : ℕ) : Prop :=
  ∃ W : Trial, W.Checked ∧ limits W (fun e v => decide (graphI e v (W.price v) true)) = true ∧
    W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    income b u + 220 + W.price (95-u) < target

theorem fund_rich (g : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H)))
    (he : directFund H.totalDegree (Raw.index H)) :
    Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
  obtain ⟨q⟩ := g.table
  obtain ⟨W,checked,halt,h₁,h₂,h₃,h₄⟩ := he
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := g.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 220) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus q g.seed checked hd
  exact hg.reject q g.seed (graph_sound (of_decide_eq_true (limits_sound halt (hg.possible g.seed hk))))

theorem pay41_stop : limits pay41 (fun e v => decide (graphI e v (pay41.price v) true)) = true := by decide +kernel
theorem pay52_stop : limits pay52 (fun e v => decide (graphI e v (pay52.price v) true)) = true := by decide +kernel
theorem pay55_stop : limits pay55 (fun e v => decide (graphI e v (pay55.price v) true)) = true := by decide +kernel
theorem pay58_stop : limits pay58 (fun e v => decide (graphI e v (pay58.price v) true)) = true := by decide +kernel
theorem pay60_stop : limits pay60 (fun e v => decide (graphI e v (pay60.price v) true)) = true := by decide +kernel

def paidExtension (b u : ℕ) : Prop :=
  (u=7 ∧ 24≤b ∧ b≤24) ∨
  (u=8 ∧ 25≤b ∧ b≤26) ∨
  (u=9 ∧ 26≤b ∧ b≤28) ∨
  (u=10 ∧ 24≤b ∧ b≤26) ∨
  (u=11 ∧ 7≤b ∧ b≤14) ∨
  (u=11 ∧ 18≤b ∧ b≤21) ∨
  (u=12 ∧ 14≤b ∧ b≤15)

theorem paid_ready (h : paidExtension b u) : extended b u ∧ directFund b u := by
  constructor
  · unfold extended
    unfold paidExtension at h
    omega
  unfold paidExtension at h
  rcases h with ⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
  · refine ⟨pay41,Passpay41.valid.checked,pay41_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay52,Passpay52.valid.checked,pay52_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay55,Passpay55.valid.checked,pay55_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay58,Passpay58.valid.checked,pay58_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay60,Passpay60.valid.checked,pay60_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay60,Passpay60.valid.checked,pay60_stop,?_⟩
    interval_cases b <;> decide +kernel
  · refine ⟨pay60,Passpay60.valid.checked,pay60_stop,?_⟩
    interval_cases b <;> decide +kernel

open Biv

theorem leftover (he : extended b u) (hx : ¬ paidExtension b u) :
    TwinPlan b u (primary.price u) 186 80 ∧
    (pay59.r ≤ b ∧ pay59.t ≤ u ∧ Ahead b u (primary.price u) pay59.z ∧
      income b u + 220 + pay59.price 80 < target) := by
  have h : u=10 ∧ 4≤b ∧ b≤5 := by
    rcases he with h|h|h|h|h|h|h|h
    · exact (hx (Or.inl h)).elim
    · exact (hx (Or.inr (Or.inl h))).elim
    · exact (hx (Or.inr (Or.inr (Or.inl h)))).elim
    · exact h
    · exact (hx (Or.inr (Or.inr (Or.inr (Or.inl h))))).elim
    · exact (hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))).elim
    · exact (hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
    · exact (hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))).elim
  rcases h with ⟨rfl,hl,hu⟩
  interval_cases b
  · exact ⟨twin_10_4,by decide +kernel⟩
  · exact ⟨twin_10_5,by decide +kernel⟩


theorem extended_price (hg : extended b u) : Below b u (220+b) (95+u) (income b u) := by
  rcases hg with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> interval_cases b <;> decide +kernel

theorem extended_to_prime (g : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H)))
    (he : extended H.totalDegree (Raw.index H)) :
    PrimeCase fam jets R H := by
  obtain ⟨hc,hu,_⟩ := extended_core he
  refine ⟨?_,hc,fun ht => (hu ht).elim,(extended_price he).sound⟩
  by_cases ha : paidExtension H.totalDegree (Raw.index H)
  · exact fund_rich g h (paid_ready ha).2
  obtain ⟨hp,hx⟩ := leftover he ha
  exact trimmed_rich g h hp hx


theorem wide_split (h : wideGarden b u) : narrow b u ∨ extended b u := by
  rcases h with hn|hh
  · exact Or.inl hn
  right
  unfold extended
  omega

theorem short_or_prime (g : Inlet ρ fam R E)
    (hit : ∃ H, Excess fam jets R 1 H primary ∧
      (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H))) :
    (∃ H, First fam jets R H ∧ ShortPick fam jets R H ∧ narrow H.totalDegree (Raw.index H)) ∨
    (∃ H, PrimeCase fam jets R H) := by
  obtain ⟨q⟩ := g.table
  obtain ⟨H,h,cap,hi,pick⟩ := g.seed.start_max q hit
  rcases routes cap hi with hg|hg|hg
  · have hlo := beyond_four g h pick hg
    have hh : First fam jets R H := ⟨h,cap,fun h => False.elim (by omega)⟩
    rcases reduce_pairs hg hlo with hn|hc
    · rcases wide_split hn with hn|he
      · exact Or.inl ⟨H,hh,pick,hn⟩
      · exact Or.inr ⟨H,extended_to_prime g h he⟩
    exact (grid_reject g (improve g hh hlo hg) hc le_rfl g.small).elim
  · exact (h.reject q g.seed (graph_sound hg)).elim
  exact (grid_reject g h hg le_rfl g.small).elim
end Inlet
end Aster71.Contact
end

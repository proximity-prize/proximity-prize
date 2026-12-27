-- EarlyRoute
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Arc053
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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


structure Inlet (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  small : Fits fam 132050
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem tall_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178363 ≤ altitude d H)
    (hd : d ≤ 132050) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (229+H.totalDegree) (98+Raw.index H) := by
  obtain ⟨P₀,hs,h₀⟩ := new_seed (E:=E) ρ fam (fun {_} hz => g.small _ hz) g.seed.count
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh hs.ne
    ((altitude_mono hd P₀).trans_lt hs.height) h₀
    (full_box.mpr ⟨hs.degree,hs.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem grid_reject (g : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132050) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178363 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

theorem early_bound_wide (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 32) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  have he : (hits fam jets H).card ≤ primary.price (Raw.index H) :=
    le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)
  exact he.trans (by
    have hh := h.full.low
    generalize Raw.index H = i at hu hh ⊢
    interval_cases i <;> decide +kernel)


theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  exact early_bound_wide src h hu (hb.trans (by decide))

theorem initial_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n) (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ firstDue H.totalDegree (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  unfold firstDue
  split
  · rename_i he
    apply h.graph q src.seed _ (fun _ => rfl)
    apply graph_sound
    rw [he.1]
    have hh := he.2
    generalize H.totalDegree = i at hh ⊢
    interval_cases i <;> decide +kernel
  split
  · rename_i he
    apply h.graph q src.seed _ (fun _ => rfl)
    apply graph_sound
    rw [he.1,he.2]
    decide +kernel
  exact early_bound src h hu hb

theorem short_next (b u : ℕ) : limits (nextTry b u) (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem beyond_four (src : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
  have hn := initial_bound src h hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hd := h.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 229) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed (next_checked _ _) hd
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  rcases ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,hb',hs,hpair,h75,h75'⟩
  · exact h'.reject q src.seed (graph_sound he)
  have hm : (hits fam jets G).card ≤ due (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact early_bound_wide src h' hq hb'
    have hh := of_decide_eq_true (limits_sound (short_next _ _) (h'.possible src.seed hk))
    exact (pick.1 G h'.toAtom hh (by unfold priority;omega)).trans (hs.resolve_left hq)
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm fee
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (last_checked _ _ _) hp
  have ht := third_ok H.totalDegree (Raw.index H) (Raw.index G)
  have he := of_decide_eq_true (limits_sound ht (hq.possible src.seed hq'))
  rcases he with he | ⟨hb₃,hu₃,hz,hoff,htot,hbq,hjq,hgq,hsq⟩
  · exact hq.reject q src.seed (graph_sound he)
  have hqsmall : (hits fam jets Q).card ≤ due (Raw.index Q) := by
    by_cases hj : Raw.index Q ≤ 4
    · exact early_bound_wide src hq hj hbq
    exact (pick.1 Q hq.toAtom ⟨hjq,hgq⟩ (by unfold priority;omega)).trans (hsq.resolve_left hj)
  let V := lastTry H.totalDegree (Raw.index H) (Raw.index G)
  let U := endTry V (Raw.index Q)
  have hu₇₅ : U.z = 75 := hz
  have ha₁ : Offset H.totalDegree (Raw.index H) (primary.price (Raw.index H)) U.z := by
    rw [hu₇₅]
    exact h75.sound
  have ha₂ : Offset G.totalDegree (Raw.index G)
      ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) U.z := by
    rw [hu₇₅]
    exact h75'.sound
  have hr : Reserve fam jets R (H*G*Q) U := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have hused : (hits fam jets (H*G*Q)).card ≤ pairDue V.t + due (Raw.index Q) := by
    unfold hits
    rw [locus_mul,locus_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans ((Nat.add_le_add hn hm).trans hpair)) hqsmall)
  have hleft : 98 - Raw.index (H*G*Q) ≤ 98 - V.t - Raw.index Q := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
      index_mul h.prime.ne_zero h'.prime.ne_zero]
    exact (Nat.sub_le_sub_left (Nat.add_le_add_right hd₂ _) _).trans (Nat.sub_sub ..).ge
  obtain ⟨P₁,hZ⟩ := src.seed.retry (W:=U) q.toSetup hQ.joint
    (lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right hused 229) (U.price_mono hleft)) htot)
  obtain ⟨hz',hx⟩ := hZ.focus q src.seed (end_checked _ _) hr
  exact end_stop _ _ (hz'.possible src.seed hx)

end Inlet
end Aster71.Contact
end
end

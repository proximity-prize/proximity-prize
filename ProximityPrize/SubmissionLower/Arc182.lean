import ProximityPrize.SubmissionLower.Arc181
import ProximityPrize.SubmissionLower.Arc064
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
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
  small : Fits fam 132029
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem tall_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178392 ≤ altitude d H)
    (hd : d ≤ 132029) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (209+H.totalDegree) (90+Raw.index H) := by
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
    (hd : d ≤ 132029) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178392 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ :=
    hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
  exact hc.sound.not_ge (grid_cost h g hf hm hg).le

theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 27) :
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


theorem short_next (u : ℕ) : limits (nextTry u) (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true := by
  unfold nextTry
  split <;> decide +kernel

theorem beyond_four (src : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 27 := by unfold garden at hg;omega
  have hn := early_bound src h hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hd := h.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 209) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed (next_checked _) hd
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  rcases ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,hb',hs⟩
  · exact h'.reject q src.seed (graph_sound he)
  have hm : (hits fam jets G).card ≤ due (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact early_bound src h' hq hb'
    have hh := of_decide_eq_true (limits_sound (short_next _) (h'.possible src.seed hk))
    exact (pick.1 G h'.toAtom hh (by unfold priority;omega)).trans (hs.resolve_left hq)
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm fee
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (last_checked _ _) hp
  exact hq.reject q src.seed (last_stop (hq.possible src.seed hq'))

theorem improve (src : Inlet ρ fam R E)
    (h : First fam jets R H) (hlo : 5 ≤ Raw.index H) (hg : garden H.totalDegree (Raw.index H)) :
    Rich fam jets R H (boostPrice H.totalDegree (Raw.index H)) := by
  obtain ⟨q⟩ := src.table
  have he := test_ready hg hlo
  unfold boostI at he
  rcases of_decide_eq_true he with he|⟨h₁,h₂,h₃,h₄⟩
  · rw [he]
    exact h.toRich
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 209) _) h₄)
  obtain ⟨checked,halt⟩ := test_ok H.totalDegree (Raw.index H)
  obtain ⟨hg',hk⟩ := hG.focus q src.seed checked hd
  exact hg'.reject q src.seed (stopped halt (hg'.possible src.seed hk))

/-- At index six, the small degrees can be handed directly to the last stage
once the count reaches the indicated fee, independently of the ordering. -/
theorem sixth (h : Rich fam jets R H n) (hv : Raw.index H = 6)
    (he : 2 ≤ H.totalDegree) (he' : H.totalDegree ≤ 5)
    (none : ∀ G, ¬ PrimeCase fam jets R G) :
    (hits fam jets H).card ≤ income H.totalDegree (Raw.index H) := by
  by_contra! hi
  have hn : narrow H.totalDegree (Raw.index H) := by unfold narrow;omega
  apply none H
  refine ⟨⟨h.toAtom,h.full,hi⟩,⟨hn,by omega⟩,fun hu => ?_,?_⟩
  · omega
  exact (priced hn).2.2.2.2.sound

theorem amplify_at {floor : ℕ} (src : Inlet ρ fam R E)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (none : ∀ G, ¬ PrimeCase fam jets R G)
    {W : Trial} {next : ℕ → ℕ → Trial}
    (hlow : limits W (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true) (hw : W.Checked) (hv : ∀ e v,goodLast (next e v))
    (ok : passesI W next H.totalDegree (Raw.index H) n floor = true) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  rw [passesI,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 209) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed hw hd
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  unfold secondI at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let V := next G.totalDegree (Raw.index G)
  have hm : (hits fam jets G).card ≤ target-(n+209+V.price (90-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu,he⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|⟨hu,hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early_bound src h' hl hu).trans he
    · have hi := of_decide_eq_true (limits_sound hlow (h'.possible src.seed hk))
      exact (pick.1 G h'.toAtom hi ha).trans hb
    · exact (pick.2 G h'.toAtom ha hb).trans (hn.trans hc)
    · exact (sixth h' hu hl hh none).trans hc
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+209+V.price (90-Raw.index H-Raw.index G))-1)+209+
        V.price (90-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed (stopped (hv _ _).2 (hq.possible src.seed hq'))

theorem priced_prime (src : Inlet ρ fam R E)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (none : ∀ G, ¬ PrimeCase fam jets R G)
    (hg : narrow H.totalDegree (Raw.index H)) :
    PrimeCase fam jets R H := by
  obtain ⟨q⟩ := src.table
  obtain ⟨test,short,next,graph,high⟩ := priced hg
  have first := amplify_at (W:=(day H.totalDegree (Raw.index H)).val)
    (next:=night false H.totalDegree (Raw.index H)) src h.toRich pick none short
    (day _ _).property (fun e v => (dusk false _ _ _ _).property) test
  have hr : Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
    rcases next with he | ⟨ht,hs⟩
    · rw [←he]
      exact first
    exact amplify_at (W:=(encore H.totalDegree (Raw.index H)).val)
      (next:=night true H.totalDegree (Raw.index H)) src first pick none hs
      (encore _ _).property (fun e v => (dusk true _ _ _ _).property) ht
  refine ⟨hr,⟨hg,?_⟩,?_,high.sound⟩
  · intro hu
    by_contra! hsmall
    have hh := graph hu
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hh
    exact hr.reject q src.seed (graph_sound hh)
  intro hu
  by_contra hx
  exact hr.large.not_ge (hr.graph q src.seed (graph_sound (graph hu)) (fun he => (hx he).elim))


theorem short_branch (ρ : K →+* k) (fam : Family)
    (hsmall : Fits fam 132029) {R : Form k} (hr : Seed fam (fieldJet E ρ fam) R)
    (q : Concrete k fam (fieldJet E ρ fam))
    (hit : ∃ H, Excess fam (fieldJet E ρ fam) R 1 H primary ∧
      (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H))) :
    ∃ H, Inlet ρ fam R E ∧ PrimeCase fam (fieldJet E ρ fam) R H := by
  have src : Inlet ρ fam R E := ⟨hr,hsmall,⟨q⟩⟩
  by_cases halt : ∃ G, PrimeCase fam (fieldJet E ρ fam) R G
  · obtain ⟨G,hg⟩ := halt
    exact ⟨G,src,hg⟩
  have none : ∀ G, ¬PrimeCase fam (fieldJet E ρ fam) R G :=
    fun G hG => halt ⟨G,hG⟩
  obtain ⟨H,h,cap,hi,pick⟩ := hr.start_max q hit
  rcases routes (b:=H.totalDegree) (u:=Raw.index H) cap hi with hg|hg|hg
  · have hlo := beyond_four src h pick hg
    have hh : First fam (fieldJet E ρ fam) R H := ⟨h,cap,fun h => False.elim (by omega)⟩
    rcases reduce_pairs hg hlo with hn|hc
    · exact ⟨H,src,priced_prime src hh pick none hn⟩
    exact (grid_reject src (improve src hh hlo hg) hc le_rfl src.small).elim
  · exact (h.reject q hr (graph_sound hg)).elim
  exact (grid_reject src h hg le_rfl src.small).elim
end Inlet
end Aster71.Contact
end
end

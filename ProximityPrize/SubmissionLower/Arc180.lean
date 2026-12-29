import ProximityPrize.SubmissionLower.FourthLaunch
import ProximityPrize.SubmissionLower.EdgeProof
import ProximityPrize.SubmissionLower.EdgePlanB
import ProximityPrize.SubmissionLower.Arc181
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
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

variable {D : Polynomial k} {S : Banner.Axis k}

theorem entryGuard : limits broad (fun b u =>
    decide (Below b u (251+b) (109+u) (primary.price u))) = true := by decide +kernel


def lightBand : Trial := ⟨0,0,0,0,[8, 11, 13, 16, 19, 22, 24, 27, 30, 28, 23, 16, 10]⟩

theorem lightGuard : limits lightBand (fun b u =>
    decide (Below b u (251+b) (109+u) (price7110 b u))) = true := by decide +kernel

private theorem lightPossible {b u : ℕ} (h : 3 ≤ u) (hd : u ≤ 3*b)
    (hc : (u ≤ 12 ∧ b ≤ broad.limit u) ∨ Edge b u)
    (hn : price7110 b u < primary.price u) : possible lightBand b u := by
  have hi : u ≤ 15 := hc.elim (fun a => a.1.trans (by decide)) (fun a => a.2.1)
  have hl : 137*b < 380*u := by
    change (1980 * max u (3*b-644) + 137*b)*1000000000000 < 2360*u*1000000000000 at hn
    omega
  refine ⟨h,by omega,hd,?_⟩
  have aux : check (fun i =>
      let v := i+3
      decide (min (max (broad.limit v) (bottom7110 v-1)) ((380*v-1)/137) ≤ lightBand.limit v))
      13 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u=i+3 := ⟨u-3,by omega⟩
  have bound := of_decide_eq_true (checked aux (show i < 13 by omega))
  refine le_trans ?_ bound
  apply le_min
  · rcases hc with he|he
    · exact he.2.trans (le_max_left ..)
    · exact (Nat.le_sub_one_of_lt he.2.2.2.2).trans (le_max_right ..)
  · omega

def PrimaryHit (ρ : K →+* k) (f : Family) (R : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] : Prop :=
  ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
    (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H))

def LightTransfer (ρ : K →+* k) (E : Type) [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Prop :=
  ∀ {f : Family} {R H : Form k} {D : Polynomial k} {S : Banner.Axis k},
    Swell.Trace ρ f D S → Source ρ f R E → Fits f 132078 →
    Rich f (fieldJet E ρ f) R H (price7110 H.totalDegree (Raw.index H)) →
    possible lightBand H.totalDegree (Raw.index H) →
    (hits f (fieldJet E ρ f) H).card ≤ primary.price (Raw.index H) → PrimaryHit ρ f R E

theorem entryPoint (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078)
    (hc : fam.labels.card = 250220000000000000) (τ : Swell.Trace ρ fam D S)
    (move : LightTransfer ρ E) :
    ∃ R : Form k, Source ρ fam R E ∧ PrimaryHit ρ fam R E := by
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => fit _ hz)
  obtain ⟨F,h,mode⟩ := fast_launch ρ fam fit q
  obtain ⟨H,hH,cap,large⟩ := h.fast_first hc fit q mode
  have hf : Seed fam (fieldJet E ρ fam) F := ⟨h.ne,h.low,h.thin,h.higher,h.vanishes,hc.symm⟩
  have hx : Excess fam (fieldJet E ρ fam) F 1 H focusOnly := by
    refine ⟨hH,by simpa using hH.divides,?_⟩
    rw [sites_one]
    refine lt_of_le_of_lt ?_ large
    have hd := index_le_degree H
    change 2000 * Raw.index H * 1000000000000 ≤
      (1980 * max (Raw.index H) (3 * H.totalDegree - 644) + 137 * H.totalDegree) * 1000000000000
    omega
  obtain ⟨active,_⟩ := hx.focus q hf PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  obtain ⟨R,hR,ha⟩ := new_seed (E:=E) ρ fam (fun {_} hz => fit _ hz) hc.symm
  have src : Source ρ fam R E := ⟨hR,ha,⟨q⟩⟩
  refine ⟨R,src,?_⟩
  by_cases high : primary.price (Raw.index H) < (hits fam (fieldJet E ρ fam) H).card
  case neg =>
    have bound := le_of_not_gt high
    have band := lightPossible active.full.low (index_le_degree H) cap (large.trans_le bound)
    have safe := of_decide_eq_true (limits_sound lightGuard band)
    have light : Rich fam (fieldJet E ρ fam) F H (price7110 H.totalDegree (Raw.index H)) :=
      ⟨hH,active.full,large⟩
    have div := return_factor hR q.toSetup light safe
    exact move τ src fit ⟨⟨hH.prime,div,hH.positive⟩,active.full,large⟩ band bound
  have rich : Rich fam (fieldJet E ρ fam) F H (primary.price (Raw.index H)) := ⟨hH,active.full,high⟩
  have first : Excess fam (fieldJet E ρ fam) F 1 H primary :=
    ⟨hH,hx.joint,by rw [sites_one]; exact high⟩
  rcases cap with cap | cap
  · have safe := of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
    exact ⟨H,first.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
  obtain ⟨safe,plan⟩ := edge_options cap
  have hr : Rich fam (fieldJet E ρ fam) R H (primary.price (Raw.index H)) :=
    ⟨(first.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
  exfalso
  rcases plan with hc | ⟨W,hW,hsmall,n,he,hj,ho,hb,hc⟩ | hecore
  · exact grid_reject src hr hc le_rfl fit
  · apply grid_reject src _ hc le_rfl fit
    refine ⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀ => ?_⟩
    have hd := hr.reserve q.toSetup he hj ho.sound
    obtain ⟨G,hG⟩ := hR.retry (W:=W) q.toSetup hr.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hb)
    obtain ⟨hg,hk⟩ := hG.focus q hR hW hd
    exact hg.reject q hR (graph_sound (hsmall (hg.possible hR hk)))
  · exact Swell.kill_edge_27_28 τ src fit hr hecore

end Aster71.Contact
end

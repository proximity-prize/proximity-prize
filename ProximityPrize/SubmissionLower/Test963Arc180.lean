import ProximityPrize.SubmissionLower.Test963HingePulse
import ProximityPrize.SubmissionLower.Test963Arc181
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

variable {D : Polynomial k} {S : Banner.Axis k}

theorem entryGuard : limits broad (fun b u =>
    decide (Below b u (220+b) (95+u) (primary.price u))) = true := by decide +kernel

theorem entryPoint963 (ρ : K →+* k) (fam : Family) (fit : Fits fam 132034)
    (hc : fam.labels.card = 250650000000000000) :
    ∃ f : Family, ∃ R : Form k, Source ρ f R E ∧ Fits f 132042 ∧ f.labels ⊆ fam.labels ∧
      f.g = fam.g ∧ f.r = fam.r ∧
      ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
        (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) := by
  obtain ⟨F,h⟩ := launch (E:=E) ρ fam fit
  obtain ⟨g⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => (fit _ hz).trans (by decide))
  obtain ⟨H,hH,cap,large⟩ := h.first hc fit g
  obtain ⟨sub,hs,hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt large)
  have hi : sub ⊆ fam.labels := hs.trans (filter_subset _ _)
  have lim : sub.card ≤ 250500000000000000 := by
    rw [hc']
    have := cap.1
    change 2240*Raw.index H*1000000000000+1 ≤ 250500000000000000
    omega
  obtain ⟨T,hsub,ht,ct⟩ := exists_subsuperset_card_eq hi lim (by omega)
  let f : Family := ⟨fam.r,fam.g,T,by omega,fun z hz => fam.mass z (ht hz),
    fun {_} hz => fam.degree (ht hz),fun _ hx _ hy he => fam.inj (ht hx) (ht hy) he⟩
  have fit' : Fits f 132042 := fun _ hz => (fit _ (ht hz)).trans (by decide)
  have hx : Excess f (fieldJet E ρ f) F 1 H primary := by
    refine ⟨hH,by simpa using hH.divides,?_⟩
    rw [sites_one]
    apply lt_of_lt_of_le (show primary.price (Raw.index H) < sub.card by omega)
    refine card_le_card (fun z hz => mem_filter.mpr ⟨hsub hz,?_⟩)
    exact (mem_filter.mp (hs hz)).2
  obtain ⟨R,hR,ha⟩ := new_seed (E:=E) ρ f (fun {_} hz => fit' _ hz) ct.symm
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ f (fun {_} hz => fit' _ hz)
  have rich : Rich f (fieldJet E ρ f) F H (primary.price (Raw.index H)) := by
    have hg : Excess f (fieldJet E ρ f) F 1 H focusOnly := ⟨hx.toAtom,hx.joint,hx.large⟩
    have hd := Reserve.one (W:=focusOnly) f (fieldJet E ρ f) F rfl rfl
    have hb := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (163*178373+186) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors 0 h.ne hH.divides).trans h.head))
    obtain ⟨hf,_,_⟩ := PassfocusOnly.valid.focus q hg.incidence hd.prior
      (fun _ hz => (site_mem.mp hz).1.2) hg.positive
      (by change H.totalDegree+0≤220;omega) (by change Raw.index H+0≤95;omega)
      hu (by decide) hg.large.le
    rw [sites_one] at hf
    have hlarge := hx.large
    rw [sites_one] at hlarge
    exact ⟨hx.toAtom,hf,hlarge⟩
  have hposs : possible broad H.totalDegree (Raw.index H) :=
    ⟨rich.full.low,cap.1.trans (by decide),index_le_degree H,cap.2⟩
  have safe := of_decide_eq_true (limits_sound entryGuard hposs)
  exact ⟨f,R,⟨hR,ha,⟨q⟩⟩,fit',ht,rfl,rfl,H,hx.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩

theorem entryPoint (ρ : K →+* k) (fam : Family) (fit : Fits fam 132034)
    (hc : fam.labels.card = 250650000000000000) (τ : Swell.Trace ρ fam D S) :
    ∃ f : Family, ∃ R : Form k, Source ρ f R E ∧ Fits f 132042 ∧ Swell.Trace ρ f D S ∧
      ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
        (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) := by
  obtain ⟨f,R,hs,hf,ht,hg,_,hex⟩ := entryPoint963 (E:=E) ρ fam fit hc
  refine ⟨f,R,hs,hf,⟨τ.positive,τ.short,?_,τ.sites,τ.clean,?_⟩,hex⟩
  · intro z hz
    rw [hg]
    exact τ.fits _ (ht hz)
  intro z hz
  rw [hg]
  exact τ.residue _ (ht hz)

#print axioms entryPoint963
#print axioms entryPoint
end Aster71.Contact
end

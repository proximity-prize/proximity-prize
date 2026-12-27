-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky060
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasCredit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
def boost (x : ℚ) (ρ : Entry) := {ρ with N := ρ.N+x, Q := ρ.Q+x}
def addFree (x : ℚ) (P : Ideal R) (ρ : Entry) := if P = ⊥ then boost x ρ else ρ
theorem boost_basic (hx : 0 ≤ x) (h : ρ.Basic) : (boost x ρ).Basic :=
  ⟨h.time,h.endTime,add_nonneg h.samples hx,add_nonneg h.charge hx,h.degree,h.height,h.reverse⟩
theorem Stated.credit (h : Stated N C E s P axis ρ) (hx : 0 ≤ x) :
    Stated N C E s P axis (addFree x P ρ) := by
  unfold addFree;split
  next hp =>
    exact ⟨boost_basic hx h.basic,h.zero,h.parent,h.early,h.degree,h.height,h.reverse,h.front,
      fun hn => (hn (h.zero hp).1).elim,h.kind⟩
  exact h
theorem plain_boost (hd : Frame c E) (hc : c.late ≤ 10) (hb : ρ.Basic) (h : c.Plain ρ) (hx : 0 ≤ x) :
    c.Plain (boost x ρ) := by
  intro r hr
  have ha : Active ρ r := hr
  have hu : r ≤ stopAt := ha.2.2.trans ((sub_le_self _ (Dual.val_nn _)).trans hb.endTime)
  have h₁ : c.eta r ≤ 1 := by
    have hh : (c.early:ℚ) ≤ 10 := by exact_mod_cast hd.order.trans hc
    have ht : (c.late:ℚ) ≤ 10 := by exact_mod_cast hc
    have he : 10*stopAt ≤ 1 := by norm_num [stopAt,Dual.val,Dual.unit,Certificate.rat]
    unfold Dual.Phase.eta
    split
    · exact (mul_le_mul hh hu ha.2.1.le (by norm_num)).trans he
    split
    · have hu' : r + Dual.val 205000 ≤ stopAt := by
        have h₀ := ha.2.2
        have h₁ := hb.endTime
        norm_num [stopAt,Dual.val,Dual.unit,Certificate.rat] at h₀ h₁ ⊢
        linarith only [h₀,h₁]
      exact (mul_le_mul ht hu' (add_nonneg ha.2.1.le (Dual.val_nn _)) (by norm_num)).trans he
    exact (mul_le_mul ht hu ha.2.1.le (by norm_num)).trans he
  have h₂ : c.payout r 0 ≤ 1 := le_trans (min_le_left _ _) h₁
  change c.payout r 0 * (ρ.N+x) ≤ ρ.Q+x
  rw [mul_add]
  exact add_le_add (h r ha) (mul_le_of_le_one_left hx h₂)
theorem free_local (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hh : c.late ≤ 10) (hx : 0 ≤ x)
    (hs : Stated N C E (val p.gap) P (isAxis P) ρ) (hl : Dual.Local c D₁ ρ)
    (hn : ρ.N = (entryAt P E τ Γ' I₀).N) (hq : ρ.Q = (entryAt P E τ Γ' I₀).Q)
    (he : ρ.t = τ) :
    Dual.Local c D₁ (addFree x P ρ) := by
  unfold addFree;split
  next hp =>
    have hf : ρ.t = stopAt := he.trans (q.age_eq.trans (ite_eq_left hp))
    refine .free hf (hs.zero hp).1 (plain_boost sd.frame hh hs.basic ?_ hx)
    intro r hr
    rw [hn,hq]
    have ha : Active (entryAt P E τ Γ' I₀) r := by
      obtain ⟨h₁,h₂,h₃⟩ := hr
      rw [he] at h₁ h₃
      exact ⟨h₁,h₂,h₃⟩
    exact (q.active ss sd pk ht).plain sd.frame r ha
  exact hl
end Iris71.Geo
end
end

/- AtlasRoster71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
def StaticPrices (Q : Motion) (g : Decoders) (w₀ : K) (Γ : Finset K) : Prop :=
  0 ≤ Q.A ∧ ∀ F : R, Prime F → Fixed F → SmallFactor F → staticFee slots F < Q.L →
    ∀ Δ ⊆ Γ, (∀ z ∈ Δ, MvPolynomial.aeval (point g w₀ z) F = 0) →
      (Δ.card:ℚ) ≤ Q.A * staticFee slots F ^ 3 * Census.scale
def mine (I₀ : Finset (Ideal R)) (owner : Ideal R → Ideal R) (P : Ideal R) :=
  I₀.filter (fun i => owner i = P)
def row (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (bag : Ideal R → Finset K)
    (I₀ : Finset (Ideal R)) (owner : Ideal R → Ideal R) (P : Ideal R) : Entry :=
  entryAt P E (activeTime N C P) (bag P) (mine I₀ owner P)
structure Roster (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (O₀ I₀ : Finset (Ideal R)) (owner : Ideal R → Ideal R)
    (bag f : Ideal R → Finset K) : Prop where
  root : ⊥ ∈ O₀
  valid : ∀ i ∈ I₀, owner i ∈ O₀
  disjoint : Set.PairwiseDisjoint (O₀:Set (Ideal R)) bag
  parts : Terminals N C p g w₀ Γ I₀ f (fun i => activeTime N C (owner i))
  rows : ∀ P ∈ O₀, Gathering N C p g w₀ Γ P (activeTime N C P) (bag P) (mine I₀ owner P) f
namespace Roster
variable (q : Roster N C p g w₀ Γ O₀ I₀ owner bag f)
include q
theorem invoices {cnt : Ideal R → ℚ} (hs : StaticPrices Q g w₀ Γ) (he : 0 < E)
    (hc : ∀ P ∈ O₀, P ≠ ⊥ → cnt P = (row N C E bag I₀ owner P).N) :
    Lens.Invoices Q O₀ id cnt := by
  intro F hf hh hb ht I hi hm
  apply (mul_le_mul_iff_left₀ Census.scale_pos).mp
  have hd : Set.PairwiseDisjoint (I:Set (Ideal R)) bag :=
    fun i h j hj => q.disjoint (hi h) (hi hj)
  have h₁ := hs.2 F hf hh hb ht (I.biUnion bag) (by
    intro y hy
    obtain ⟨i,h,m⟩ := mem_biUnion.mp hy
    exact (q.rows i (hi h)).sub m)
    (by
      intro y hy
      obtain ⟨i,h,m⟩ := mem_biUnion.mp hy
      exact (q.rows i (hi h)).ground y m F (hm i h))
  rw [card_biUnion hd,Nat.cast_sum] at h₁
  apply le_trans _ h₁
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i h => ?_
  have hn : i ≠ ⊥ := by
    rintro rfl
    exact hf.ne_zero (Ideal.mem_bot.mp (hm _ h))
  rw [hc i (hi h) hn]
  exact (q.rows i (hi h)).take_le he
theorem invoice (hs : StaticPrices Q g w₀ Γ) (he : 0 < E) (hp : P ∈ O₀) :
    Invoice Q P (row N C E bag I₀ owner P).N := by
  refine ⟨hs.1,fun F hf hh hb ht hm => ?_⟩
  apply (mul_le_mul_iff_left₀ Census.scale_pos).mp
  exact ((q.rows P hp).take_le he).trans (hs.2 F hf hh hb ht _ (q.rows P hp).sub
    fun z hz => (q.rows P hp).ground z hz F hm)
end Roster
end Iris71.Geo
end
end

/- AtlasRosterTotals71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
namespace Roster
variable (q : Roster N C p g w₀ Γ O₀ I₀ owner bag f)
include q
theorem collapse (v : ℚ → Ideal R → ℚ) :
    (∑ P ∈ O₀, ∑ i ∈ mine I₀ owner P, v (activeTime N C P) i) =
      ∑ i ∈ I₀, v (activeTime N C (owner i)) i := by
  rw [← sum_fiberwise_of_maps_to q.valid]
  refine sum_congr rfl fun P _ => sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]
theorem side (ss : Survey N G C E p tab) (hd : Designed p) (l : Pane)
    (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab) :
    (∑ P ∈ O₀, ratedH l E P) ≤ 1496 := by
  let A₀ := O₀.filter (fun P => P ≠ ⊥)
  have h₁ : ∀ P ∈ A₀, P ∈ O₀ ∧ P ≠ ⊥ := fun _ h => mem_filter.mp h
  have h₂ := ss.aggregate hd l hf (U₀:=A₀) (M:=id) (ax:=isAxis) (t:=activeTime N C)
    Function.injective_id.injOn
    (fun i hi => (q.rows i (h₁ i hi).1).regular (h₁ i hi).2)
    (fun i hi => (q.rows i (h₁ i hi).1).early (h₁ i hi).2)
    (fun i hi => (q.rows i (h₁ i hi).1).low) (fun i hi => (q.rows i (h₁ i hi).1).high)
  simpa only [A₀,id_eq,sum_filter,ite_not,ratedH] using h₂
theorem fees (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E) :
    (∑ P ∈ O₀, (directFee E P + ∑ i ∈ mine I₀ owner P, kidLoss (activeTime N C P) i))
      ≤ (967/1000*Census.scale + curveBill I₀ (fun i => activeTime N C (owner i))) := by
  rw [sum_add_distrib,q.collapse kidLoss]
  have h₁ := allowance_sum (q.side ss hd firstPane ss.left) (q.side ss hd secondPane ss.right)
  exact (add_le_add h₁ (q.parts.split_loss ss sd)).trans (by norm_num [Census.scale] <;> linarith)
theorem retain (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E) :
    (∑ P ∈ O₀, ((bag P).card:ℚ)) ≤
      (∑ P ∈ O₀, (row N C E bag I₀ owner P).N)*Census.scale + (967/1000*Census.scale + curveBill I₀ (fun i => activeTime N C (owner i))) := by
  apply le_trans _ (add_le_add le_rfl (q.fees ss hd sd))
  rw [Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun _ _ => retained_cover _ _
end Roster
end Iris71.Geo
end
end

/- AtlasRosterAll71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
namespace Roster
variable (q : Roster N C p g w₀ Γ O₀ I₀ owner bag f)
include q
theorem assemble (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hh : c.late ≤ 10)
    (hs : StaticPrices p.G g w₀ Γ) (hp : ParentPrices c D₁ E g w₀ Γ h) (hx : 0 ≤ extra)
    (hq : firstPane.FixedPressure N C tab start (val p.gap) Dual.gap
      ((∑ i ∈ I₀, kidPay E (activeTime N C (owner i)) i) + extra))
    (hc : (Γ.card:ℚ) + curveBill I₀ (fun i => activeTime N C (owner i)) ≤ (∑ P ∈ O₀, ((bag P).card:ℚ)) + extra*Census.scale + cost)
    {loss : ℚ} (hl : 967/1000*Census.scale+cost ≤ loss) :
    Accounted N C E p tab c D₁ Γ loss := by
  let _ : Nonempty Entry := ⟨row N C E bag I₀ owner ⊥⟩
  have hget := fun P hP => (q.rows P hP).certify ss sd pk ht hd (q.invoice hs ss.scale.large hP) hp
  choose! v hv hw hn hy ha using hget
  let u : Ideal R → Entry := fun P => addFree extra P (v P)
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap, Dual.val, Dual.unit, Certificate.rat]] at hq
  refine ⟨Ideal R,O₀,id,isAxis,u,_,⟨fun P hP => (hv P hP).credit hx,Function.injective_id.injOn⟩,
    q.invoices hs ss.scale.large ?_,?_,?_,hq,?_⟩
  · intro P hP he
    simpa only [u,addFree,ite_eq_right he,row] using hn P hP
  · intro P hP
    exact free_local (q.rows P hP) ss sd pk ht hh hx (hv P hP) (hw P hP) (hn P hP)
      (hy P hP) (ha P hP)
  · have eq : ∀ P ∈ O₀, (u P).Q = (∑ i ∈ mine I₀ owner P, kidPay E (activeTime N C P) i)
        + if P = ⊥ then extra else 0 := by
      intro P hP
      by_cases he : P = ⊥
      · simp only [u,addFree,ite_eq_left he,boost]
        exact congrArg (· + extra) (hy P hP)
      simp only [u,addFree,ite_eq_right he,add_zero]
      exact hy P hP
    rw [sum_congr rfl eq,sum_add_distrib,q.collapse (kidPay E),sum_ite_eq',ite_eq_left q.root]
  have eq : ∀ P ∈ O₀, (u P).N = (row N C E bag I₀ owner P).N
      + if P = ⊥ then extra else 0 := by
    intro P hP
    by_cases he : P = ⊥
    · simp only [u,addFree,ite_eq_left he,boost]
      exact congrArg (· + extra) (hn P hP)
    simp only [u,addFree,ite_eq_right he,add_zero]
    exact hn P hP
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq',ite_eq_left q.root,add_mul]
  linarith only [hc,hl,q.retain ss hd sd]
end Roster
end Iris71.Geo
end
end

/- AtlasSelection71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
def gate (p : Parameters) := start+val p.gap+1/1000000
def cutoff (p : Parameters) (d : ℕ) : ℚ := if d = 4 then gate p else stair middle 0 d
structure Pick (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (J : Ideal R) : Prop where
  prime : J.IsPrime
  proper : dim J < 5
  small : age N C J ≤ cutoff p (dim J)
  pure : ∀ P : Ideal R, P.IsPrime → P < J → dim P < 5 → cutoff p (dim P) < age N C P
structure Selection (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters)
    (g : Decoders) (w₀ : K) (Γ : Finset K) (cut : K → Ideal R) : Prop where
  has : ∀ v ∈ Γ, Pick N C p (cut v)
  onMark : ∀ v ∈ Γ, cut v ≤ stamp g w₀ v
theorem selection (p : Parameters) (hz : ∀ z ∈ Γ, N.top (stamp g w₀ z) = 0) :
    ∃ cut, Selection N C p g w₀ Γ cut := by
  have there (z) (h : z ∈ Γ) : ∃ J, Pick N C p J ∧ J ≤ stamp g w₀ z := by
    let U := (Finset.range 5).filter fun d =>
      ∃ J : Ideal R, J.IsPrime ∧ J ≤ stamp g w₀ z ∧ dim J = d ∧ age N C J ≤ cutoff p d
    have h₀ : 0 ∈ U := by
      refine mem_filter.mpr ⟨mem_range.mpr (by decide),_,stamp_prime ..,le_rfl,stamp_dim ..,?_⟩
      simp [age,hz z h,cutoff,stair]
    have hh : U.Nonempty := ⟨_,h₀⟩
    obtain ⟨hd,J,hj,hle,he,ht⟩ := mem_filter.mp (max'_mem U hh)
    refine ⟨J,⟨hj,he.trans_lt (mem_range.mp hd),by rw [he];exact ht,?_⟩,hle⟩
    intro P hp hl hu
    by_contra! hg
    have hm : dim P ∈ U := mem_filter.mpr ⟨mem_range.mpr hu,P,hp,hl.le.trans hle,rfl,hg⟩
    have hs := dim_strict hp hl hj.ne_top
    exact hs.not_ge ((le_max' _ _ hm).trans he.symm.le)
  choose! u hu hv using there
  exact ⟨u,hu,hv⟩
theorem Pick.antichain (q : Pick N C p J) (r : Pick N C p P) (h : J ≤ P) : J = P := by
  by_contra h₀
  exact q.small.not_gt (r.pure J q.prime (lt_of_le_of_ne h h₀) q.proper)
theorem Pick.above (q : Pick N C p J) (hp : P.IsPrime) (h : P < J) (hd : dim P = 4) :
    gate p < age N C P := by
  simpa [hd,cutoff] using q.pure P hp h (by omega)
theorem Pick.clear (q : Pick N C p J) : Over N C J 4 (start+val p.gap) := by
  intro P hp h hd
  exact (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 1/1000000)).trans (q.above hp h hd).le
theorem Pick.late (q : Pick N C p J) (sd : Schedule p c E) (hd : dim J ≤ 2) :
    Late N C J (dim J) middle := by
  refine ⟨q.prime,rfl,le_rfl,(middle_lt.trans stop_lt).le,?_,?_⟩
  · have hh := q.small
    interval_cases he : dim J <;> exact hh
  intro P hp hl hh
  have hn := q.pure P hp hl hh
  by_cases he : dim P = 4
  · rw [he]
    change minCut ≤ _
    apply le_trans _ (q.clear _ hp hl he)
    exact add_le_add_right sd.first _
  rw [cutoff,ite_eq_right he] at hn
  exact hn.le
end Iris71.Geo
end
end

/- AtlasOwner71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
structure Chosen (N : Net Ω (Fin 5)) (C : ℕ) (J P : Ideal R) : Prop where
  cover : P ≤ J
  real : P ≠ ⊥ → P.IsPrime ∧ dim P = 3 ∧ age N C P ≤ stopAt
  least : ∀ M : Ideal R, M.IsPrime → dim M = 3 → M ≤ J → (if P = ⊥ then stopAt else age N C P) ≤ age N C M
theorem findOwner (N : Net Ω (Fin 5)) (C : ℕ) (J : Ideal R) :
    ∃ P, Chosen N C J P := by
  by_cases h : ∃ j, ∃ P : Ideal R, P.IsPrime ∧ dim P = 3 ∧ P ≤ J ∧
      age N C P ≤ stopAt ∧ j = N.top P
  · obtain ⟨P,hp,hd,hj,ht,he⟩ := Nat.find_spec h
    refine ⟨P,hj,fun _ => ⟨hp,hd,ht⟩,?_⟩
    intro M hm hm' hl
    have hn : P ≠ ⊥ := by intro hb;rw [hb,dim_zero_ideal,Fintype.card_fin] at hd;omega
    rw [ite_eq_right hn]
    rcases le_total stopAt (age N C M) with ha|ha
    · exact ht.trans ha
    have hh : N.top P ≤ N.top M := he.symm.trans_le (Nat.find_min' h ⟨M,hm,hm',hl,ha,rfl⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by unfold Atlas71.Physical.factor;positivity)
  refine ⟨⊥,bot_le,fun he => (he rfl).elim,?_⟩
  intro M hm hd hl
  rw [ite_eq_left rfl]
  exact le_of_not_ge fun ht => h ⟨_,M,hm,hd,hl,ht,rfl⟩
def seating (N : Net Ω (Fin 5)) (C : ℕ) (J : Ideal R) := (findOwner N C J).choose
theorem seated (N : Net Ω (Fin 5)) (C : ℕ) (J : Ideal R) :
    Chosen N C J (seating N C J) := (findOwner N C J).choose_spec
theorem Chosen.high (h : Chosen N C J P) : activeTime N C P ≤ stopAt := by
  unfold activeTime;split
  · exact le_rfl
  next hn => exact max_le (start_lt.trans middle_lt).le (h.real hn).2.2
theorem Chosen.high3 (h : Chosen N C J P) (q : Pick N C p J) (hd : dim J = 3) :
    activeTime N C P ≤ middle := by
  have ht := q.small
  rw [hd] at ht
  have hm : (if P = ⊥ then stopAt else age N C P) ≤ middle :=
    (h.least J q.prime hd le_rfl).trans ht
  unfold activeTime
  split <;> rename_i he
  · rwa [ite_eq_left he] at hm
  rw [ite_eq_right he] at hm
  exact max_le start_lt.le hm
theorem Chosen.low (h : Chosen N C J P) (q : Pick N C p J) (hd : dim J ≤ 2) :
    middle < activeTime N C P := by
  unfold activeTime;split
  · exact middle_lt
  next hn =>
    obtain ⟨hp,he,_⟩ := h.real hn
    have hl : P < J := lt_of_le_of_ne h.cover (by rintro rfl;omega)
    have ht := q.pure P hp hl (by omega)
    rw [he] at ht
    exact lt_of_lt_of_le ht (le_max_right _ _)
theorem Chosen.early (h : Chosen N C J P) (q : Pick N C p J) (hn : P ≠ ⊥) :
    Early N C P start (val p.gap) (activeTime N C P) := by
  refine ⟨by rw [activeTime,ite_eq_right hn];exact le_max_right _ _,?_⟩
  intro M hm hl hd
  exact q.clear M hm (hl.trans_le h.cover) hd
end Iris71.Geo
end
end

/- AtlasOwnerTime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
theorem Pick.over_three (q : Pick N C p J) : Over N C J 3 middle := by
  intro M hm hl hd
  have hh := q.pure M hm hl (by omega)
  rw [hd] at hh
  exact hh.le
theorem Pick.over_two (q : Pick N C p J) : Over N C J 2 start := by
  intro M hm hl hd
  have hh := q.pure M hm hl (by omega)
  rw [hd] at hh
  exact hh.le
theorem Pick.later (q : Pick N C p J) (hd : 1 ≤ dim J) (hu : dim J ≤ 2)
    (hs : Over N C J 3 τ) : Later N C J (rankKid J) start (val p.gap) Dual.gap (τ-start) := by
  refine ⟨?_,q.clear,by rw [add_sub_cancel];exact hs,q.over_two⟩
  have h := q.small
  unfold rankKid
  interval_cases he : dim J
  · change age N C J ≤ lastAt at h
    have hh : lastAt = baseTime start Dual.gap (1-1) := by
      norm_num [baseTime,lastAt,start,Dual.gap,Dual.val,Dual.unit,Certificate.rat]
    rwa [← hh]
  exact h
theorem Chosen.later (h : Chosen N C J P) (q : Pick N C p J) (hd : 1 ≤ dim J) (hu : dim J ≤ 2) :
    Later N C J (rankKid J) start (val p.gap) Dual.gap (activeTime N C P-start) := by
  apply q.later hd hu
  intro M hm hl he
  have hh := h.least M hm he hl.le
  unfold activeTime;split <;> rename_i hn
  · rwa [ite_eq_left hn] at hh
  rw [ite_eq_right hn] at hh
  exact max_le (start_lt.le.trans (q.over_three M hm hl he)) hh
def fiber (Δ : Finset K) (cut : K → Ideal R) (J : Ideal R) :=
  Δ.filter fun z => cut z = J
theorem fiber_mem {v : K} : v ∈ fiber Δ cut J ↔ v ∈ Δ ∧ cut v = J := mem_filter
theorem fiber_sum (Δ : Finset K) (cut : K → Ideal R) (hh : ∀ v ∈ Δ, cut v ∈ I₀) :
    (∑ J ∈ I₀, ((fiber Δ cut J).card:ℚ)) = Δ.card := by
  have h := sum_fiberwise_of_maps_to hh (fun _ => (1:ℚ))
  simpa [fiber] using h
theorem fiber_disjoint (Δ : Finset K) (cut : K → Ideal R) (I₀ : Finset (Ideal R)) :
    Set.PairwiseDisjoint (I₀:Set (Ideal R)) (fiber Δ cut) := by
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    h ((fiber_mem.mp h₁).2.symm.trans (fiber_mem.mp h₂).2)
theorem Selection.fiber_on (q : Selection N C p g w₀ Γ cut) (hs : Δ ⊆ Γ) :
    On g w₀ J (fiber Δ cut J) := by
  intro z hz f hf
  obtain ⟨h,he⟩ := fiber_mem.mp hz
  rw [← he] at hf
  exact q.onMark z (hs h) hf
end Iris71.Geo
end
end

/- AtlasApproved71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
def home (N : Net Ω (Fin 5)) (C : ℕ) (cut : K → Ideal R) := seating N C ∘ cut
def sponsors (N : Net Ω (Fin 5)) (C : ℕ) (Δ : Finset K) (cut : K → Ideal R) :=
  insert ⊥ (Δ.image (home N C cut))
def kids (Δ : Finset K) (cut : K → Ideal R) := (Δ.image cut).filter fun J => dim J ≤ 2
def Usable (N : Net Ω (Fin 5)) (C : ℕ) (J : Ideal R) : Prop :=
  1 ≤ dim J ∧ dim J ≤ 3 ∧
  (dim J ≤ 2 → Child J (rankKid J)) ∧
  (seating N C J ≠ ⊥ → Parent (seating N C J) (isAxis (seating N C J)))
structure Regular (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters)
    (g : Decoders) (w₀ : K) (Γ Δ : Finset K) (cut : K → Ideal R) : Prop
    extends Selection N C p g w₀ Γ cut where
  sub : Δ ⊆ Γ
  ok : ∀ z ∈ Δ, Usable N C (cut z)
namespace Regular
variable (q : Regular N C p g w₀ Γ Δ cut)
include q
theorem kid (h : J ∈ kids Δ cut) :
    Pick N C p J ∧ 1 ≤ dim J ∧ dim J ≤ 2 ∧ Child J (rankKid J) := by
  obtain ⟨hi,hd⟩ := mem_filter.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact ⟨q.has v (q.sub hv),(q.ok v hv).1,hd,(q.ok v hv).2.2.1 hd⟩
theorem terminals : Terminals N C p g w₀ Γ (kids Δ cut) (fiber Δ cut)
    (fun i => activeTime N C (seating N C i)) := by
  refine ⟨fun i hi j hj => (q.kid hi).1.antichain (q.kid hj).1,
    fun i hi => (q.kid hi).2.2.2,?_,fun i hi => (seated N C i).high,?_,
    fun i hi => q.fiber_on q.sub,fun i _ z hz => q.sub (fiber_mem.mp hz).1⟩
  · intro i hi
    obtain ⟨h,h₁,h₂,_⟩ := q.kid hi
    exact (seated N C i).later h h₁ h₂
  intro i hi
  exact (seated N C i).low (q.kid hi).1 (q.kid hi).2.2.1
theorem sponsor (hp : P ∈ sponsors N C Δ cut) (hn : P ≠ ⊥) :
    Parent P (isAxis P) ∧ Early N C P start (val p.gap) (activeTime N C P) ∧
      activeTime N C P ≤ stopAt := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_insert.mp hp).resolve_left hn)
  have h := seated N C (cut v)
  exact ⟨(q.ok v hv).2.2.2 hn,h.early (q.has v (q.sub hv)) hn,h.high⟩
theorem sponsors_on : On g w₀ P (fiber Δ (home N C cut) P) := by
  intro z hz F hf
  obtain ⟨hv,he⟩ := fiber_mem.mp hz
  rw [←he] at hf
  exact q.onMark z (q.sub hv) ((seated N C (cut z)).cover hf)
theorem cover (ht : middle < activeTime N C P) :
    ((fiber Δ (home N C cut) P).card:ℚ) ≤
      ∑ i ∈ mine (kids Δ cut) (seating N C) P, ((fiber Δ cut i).card:ℚ) := by
  let I := mine (kids Δ cut) (seating N C) P
  have hs : fiber Δ (home N C cut) P ⊆ I.biUnion (fiber Δ cut) := by
    intro v hv
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    have hh := (q.ok v h).2.1
    have hl : dim (cut v) ≤ 2 := by
      by_contra! hn
      rw [← he] at ht
      exact ht.not_ge ((seated N C (cut v)).high3 (q.has v (q.sub h)) (by omega))
    exact mem_biUnion.mpr ⟨cut v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut h,hl⟩,he⟩,
      fiber_mem.mpr ⟨h,rfl⟩⟩
  have h := card_le_card hs
  rw [card_biUnion (fiber_disjoint Δ cut I)] at h
  exact_mod_cast h
end Regular
end Iris71.Geo
end
end

/- AtlasAssembled71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
namespace Regular
variable (q : Regular N C p g w₀ Γ Δ cut)
include q
theorem roster : Roster N C p g w₀ Γ (sponsors N C Δ cut) (kids Δ cut) (seating N C)
    (fiber Δ (home N C cut)) (fiber Δ cut) := by
  refine ⟨mem_insert_self ..,?_,fiber_disjoint ..,q.terminals,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C cut) hz)
  intro P hP
  refine ⟨fun hn => (q.sponsor hP hn).1,fun hn => (q.sponsor hP hn).2.1,rfl,?_,
    q.sponsors_on,fun _ h => q.sub (fiber_mem.mp h).1,
    q.terminals.trim (filter_subset ..) ?_,fun i hi => ?_,q.cover⟩
  · by_cases he : P = ⊥
    · exact (ite_eq_left he).le
    exact (q.sponsor hP he).2.2
  · intro i hi
    exact congrArg (activeTime N C) (mem_filter.mp hi).2
  rw [← (mem_filter.mp hi).2]
  exact (seated N C i).cover
def price (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (Δ : Finset K) (cut : K → Ideal R) :=
  ∑ i ∈ kids Δ cut, kidPay E (activeTime N C (seating N C i)) i
theorem finish (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hh : c.late ≤ 10)
    (hs : StaticPrices p.G g w₀ Γ) (hp : ParentPrices c D₁ E g w₀ Γ h) (hx : 0 ≤ extra)
    (hq : firstPane.FixedPressure N C tab start (val p.gap) Dual.gap (price N C E Δ cut + extra))
    (hc : (Γ.card:ℚ) + curveBill (kids Δ cut) (fun i => activeTime N C (seating N C i)) ≤ Δ.card + extra*Census.scale + cost)
    {loss : ℚ} (hl : 967/1000*Census.scale+cost ≤ loss) :
    Accounted N C E p tab c D₁ Γ loss := by
  refine q.roster.assemble ss hd sd pk ht hh hs hp hx hq ?_ hl
  rwa [fiber_sum (I₀:=sponsors N C Δ cut) Δ (home N C cut) (fun v hv => mem_insert_of_mem (mem_image_of_mem _ hv))]
end Regular
end Iris71.Geo
end
end

/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
theorem full_simplex (a : ℕ) (ha : a ≤ 14448) : standard (Fin 5) Ω ^ a ≤ wideBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [wideBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_five] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  refine ⟨by omega, by omega,?_⟩
  intro i
  fin_cases i
  · change m 3 ≤ 3611999+1;omega
  change m 4 ≤ 277199+1;omega
theorem degree_power_sub {a : ℕ} (P : Ideal R) (h : standard (Fin 5) Ω ^ a ≤ wideBox) :
    (a:ℚ)^dim P*deg P (standard (Fin 5) Ω) ≤ deg P wideBox := by
  rw [←deg_pow (standard_good _ _)]
  exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω limits) h
theorem area5_standard (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
theorem parts_count (hp : ∀ P ∈ I₀, P.IsPrime) (hd : ∀ P ∈ I₀, dim P = d)
    (hs : (∑ P ∈ I₀, area5 P d) ≤ x) : (I₀.card:ℚ)*(14448/88024:ℚ)^d ≤ x := by
  simpa using (sum_le_sum (s:=I₀) fun i hi => area5_floor (hp i hi) (hd i hi)).trans hs
end Iris71.Geo
end
end

/- AtlasPowerBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
def PowersFree (π : R →ₐ[K] S) (J : Ideal S) (n : ℕ) (j : σ) : Prop :=
  ∀ r : Fin n → R, (∑ i, π (r i) * MvPolynomial.X j ^ i.val) ∈ J → ∀ i, π (r i) ∈ J
theorem PowersFree.indep (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) :
    LinearIndependent E (fun i : Fin n => δ (MvPolynomial.X j) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a b hb ha using fun i => hm (c i)
  let D := ∏ i, b i
  let f := fun i => a i * ∏ j ∈ univ.erase i, b j
  have hn : θ D ≠ 0 := by
    unfold D;rw [map_prod];exact prod_ne_zero_iff.mpr fun i _ => hb i
  have hh (i) : θ (f i) = θ D * c i := by
    have hx : b i * (∏ j ∈ univ.erase i, b j) = D := mul_prod_erase _ b (mem_univ _)
    rw [←ha i,←hx,map_mul]
    rw [map_mul]
    field_simp [hb i]
  have hv (i) : δ (π (f i)) = algebraMap E L (θ D * c i) := by
    rw [← hh,←AlgHom.comp_apply,h]
    rfl
  have ht : (∑ i, π (f i) * MvPolynomial.X j ^ i.val) ∈ RingHom.ker δ := by
    rw [RingHom.mem_ker,map_sum]
    simp only [Algebra.smul_def] at hc
    simp only [map_mul,hv,map_pow,mul_assoc]
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ hc
  have hz := RingHom.mem_ker.mp (hp f ht i)
  change δ (π (f i)) = 0 at hz
  rw [hv] at hz
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) {m : ℕ} (he : n ≤ m) :
    n ≤ extensionSize E δ m := by
  have := ((standard_good σ K).pow m).2
  let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
  have hu (i : Fin n) : δ (MvPolynomial.X j) ^ i.val ∈ U := by
    apply over_mem
    refine ⟨MvPolynomial.X j ^ i.val,?_,map_pow δ _ _⟩
    change MvPolynomial.X j ^ i.val ∈ standard σ K ^ m
    rw [standard_pow,mem_restrictTotalDegree]
    exact ((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
  haveI : Module.Finite E U := by unfold U;infer_instance
  simpa [extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasPowerFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
variable [Infinite K]
theorem powers_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) = dim (RingHom.ker θ)) (hfree : PowersFree π (RingHom.ker δ) n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (l.map (carry π)) = (d:ℚ)*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := horizontal hm h hp (hd.le.trans hq) hq
  refine ⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
  intro l hl hd'
  obtain ⟨s,hs⟩ := horizontal hm h hl (hd.le.trans hd') hd'
  have he := (hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
  rw [hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor (hj : J.IsPrime)
    (π : R →ₐ[K] S) (hd : dim J = dim (J.comap π)) (hfree : PowersFree π J n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (J.comap π) ≤ l.length →
      mixed J (l.map (carry π)) = (d:ℚ)*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd)
    (by rw [ker_geomPoint];exact hfree)
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPowerTangent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
theorem derivation_free [CharP K p] (hp : J.IsPrime) (D : Derivation K S S)
    (hj : D (MvPolynomial.X j) ∉ J) (hπ : ∀ r, D (π r) = 0)
    (hD : ∀ f ∈ J, D f ∈ J) (h : n ≤ p) : PowersFree π J n j := by
  induction n with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    intro r hr i
    let x := (MvPolynomial.X j : S)
    let g : Fin n → R := fun i => (i.succ.val:R) * r i.succ
    have he : D (∑ i, π (r i) * x ^ i.val) = D x * (∑ i, π (g i) * x ^ i.val) := by
      rw [Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
        nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
      unfold g
      rw [map_mul,map_natCast,Fin.val_succ]
      ring
    have hm := hD _ hr
    rw [he] at hm
    have ht := ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
    have hs (v : Fin n) : π (r v.succ) ∈ J := by
      have hn : (v.succ.val:K) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
      have hh := ht v
      unfold g at hh
      rw [map_mul,map_natCast] at hh
      refine (hp.mem_or_mem hh).resolve_left ?_
      rw [←map_natCast (algebraMap K S)]
      exact fun hz => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        ((isUnit_iff_ne_zero.mpr hn).map _))
    refine Fin.cases ?_ hs i
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
    exact (J.add_mem_iff_left (J.sum_mem fun v _ => Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename {f : ι → σ} (D : Derivation K S S)
    (hx : ∀ i, D (MvPolynomial.X (f i)) = 0) (a : R) :
    D (rename f a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C];exact D.map_algebraMap _
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end Atlas71.Multi
end
end

/- AtlasPowerJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
theorem one_free (h : ¬ OneLight P) (hf : F ∈ P) : pderiv 3 F ∈ P ∧ pderiv 4 F ∈ P :=
  ⟨Classical.byContradiction fun h' => h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h' => h ⟨F,hf,Or.inr h'⟩⟩
theorem seed_normal (hp : P.IsPrime) (h : ¬TwoLight P) :
    ∃ D : Derivation Ω R R, (∀ f ∈ P, D f ∈ P) ∧
      (∀ i, D (MvPolynomial.X (xSlot slots i)) = 0) ∧ ∃ j, D (MvPolynomial.X j) ∉ P := by
  by_cases hh : OneLight P
  · obtain ⟨F,hF,h'⟩ := hh
    let D : Derivation Ω R R := (pderiv 3 F) • pderiv 4 - (pderiv 4 F) • pderiv 3
    have he (i : Fin 5) : D (MvPolynomial.X i) = pderiv 3 F * pderiv 4 (MvPolynomial.X i : R) -
        pderiv 4 F * pderiv 3 (MvPolynomial.X i : R) := rfl
    refine ⟨D,fun f hf => Classical.byContradiction fun hn => h ⟨F,hF,f,hf,hn⟩,?_,?_⟩
    · intro i
      rw [he,pderiv_X_of_ne (show xSlot slots i ≠ 4 by fin_cases i <;> decide),
        pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),mul_zero,mul_zero,sub_zero]
    rcases h' with h'|h'
    · exact ⟨4,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (4:Fin 5) ≠ 3 by decide)]
                  simpa using h'⟩
    exact ⟨3,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (3:Fin 5) ≠ 4 by decide)]
                simpa using h'⟩
  refine ⟨pderiv 3,fun f hf => (one_free hh hf).1,fun i =>
    pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),3,?_⟩
  rw [pderiv_X_self]
  exact hp.one_notMem
theorem powers_jet (hp : P.IsPrime) (h : ¬ TwoLight P) :
    ∃ j, PowersFree fromJet P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨D,hd,hv,j,hj⟩ := seed_normal hp h
  exact ⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound (hp : P.IsPrime) (h : ¬ TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
  obtain ⟨j,hj⟩ := powers_jet hp h
  obtain ⟨a,ha,he⟩ := projection_floor hp fromJet hd hj
  have hh := he _ (ProperList.replicate jet_box_good (dim P)) (by
    rw [List.length_replicate];exact hd.ge)
  rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
  rw [deg,deg,hh,hd]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end Iris71.Geo
end
end
end Twice

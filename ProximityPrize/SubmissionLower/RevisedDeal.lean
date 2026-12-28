import ProximityPrize.SubmissionLower.RevisedControl
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {v : Family}

/-- These are the local data that do not depend on the choice of family. -/
structure Measured (b : QuotePanel) (r : Entry) : Prop where
  start : val 215000 ≤ r.t
  stop : r.t ≤ val b.stop
  count : 0 ≤ r.N
  ceiling : r.N ≤ 251
  debit : 0 ≤ r.Q
  pay : r.Q ≤ rat 200 b.sheet.law.hi
  degree : 0 ≤ r.G
  height : 0 ≤ r.H
  other : 0 ≤ r.J
  low : r.G/2 ≤ r.H
  half : r.G/2 ≤ r.J
  plain : b.sheet.law.Paid r (fun _ => 0)

/-- Small groups need no single-parent motion estimate. -/
theorem Measured.minor (h : Measured b r) (a : b.well = true)
    (side : val b.sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    b.Assessed r := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=b.sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega

def CapsAt (b : QuotePanel) (r : Entry) : Prop :=
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val z.H ∧ r.sJ ≤ val z.H ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C


def AdmitGrade (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) : Prop :=
  (r.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*r.g ≤ r.N) ∧
  (r.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*r.h ≤ r.N)
def WithGrade (r : Entry) (v : Family) := {r with family := v}

def OpenGroup (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N ∧ r.t < val b.stop ∧
  val 6000000*r.H < r.N ∧ val 3030000*r.J < r.N

def Offer (b : QuotePanel) (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) :=
  ∃ v : Family, let y := WithGrade r v
    (y.family.useG → baseProjection.Screen D.g P) ∧
    (y.family.useH → firstProjection.lens.Screen D.h P) ∧
    Item b y ∧ CapsAt b y

theorem Measured.deal (h : Measured b r) (a : b.well = true)
    (l : Auction.Licensed b.sheet.book) (i : b.indexed = true)
    (side : r.t < val b.stop → val b.sheet.law.tax.s * r.Q ≤ r.H)
    (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : OpenGroup b r → Offer b D P r) :
    ∃ v : Family, AdmitGrade D P (WithGrade r v) ∧ b.Assessed (WithGrade r v) := by
  have base : AdmitGrade D P (WithGrade r .base) := by
    simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
  have free (hh : val b.free.q*r.N ≤ r.Q) :
      b.Assessed (WithGrade r .base) :=
    Or.inl ⟨h.count,h.ceiling,h.stop,hh,(show 0 ≤ (0:ℚ) from le_rfl),le_rfl,h.height,h.other⟩
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact ⟨.base,base,free cost⟩
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine ⟨.base,base,free ?_⟩
    simp only [QuotePanel.free]
    exact hv
  have hm (v : Family) : Measured b (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=1) (.inl rfl)
      (fun _ => hf) (by intro;omega)⟩
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=2) (.inr rfl)
      (by intro;omega) (fun _ => hb)⟩
  obtain ⟨v,hg,hh,it,caps⟩ := handle ⟨cost,he,hf,hb⟩
  refine ⟨v,⟨?_,?_⟩,it.assessed ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,side he,
    h.degree,h.height,h.other,h.low,h.half,h.plain,caps⟩ a l i⟩
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        rw [fg]
        change 3/100*r.G ≤ r.N
        norm_num [Dual.val,Dual.unit,rat] at hf
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      rw [fh]
      change 303/10000*r.H ≤ r.N
      norm_num [Dual.val,Dual.unit,rat] at hf
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

end Iris71.Certificate.Corridor.Section
end
end

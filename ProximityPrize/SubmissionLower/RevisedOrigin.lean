import ProximityPrize.SubmissionLower.RevisedKids
import ProximityPrize.SubmissionLower.RevisedAccord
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

theorem clock_eq (t : ℚ) : t-value 215000+Lines.gap = timeL t := by
  norm_num [timeL,lastAt,value,rat,Lines.gap]
  ring

theorem Regular.loss_eq (q : Regular N C i j g w Γ Δ cut) (J : Ideal R) :
    q.children.loss J = adjustment N C i J := by
  change (if rankKid J = 1 then surfaceLoss J else
    Lines.charge J (closeTime i N C (seating N C i J)-value 215000)) = _
  rw [Lines.charge,clock_eq]
  rfl

def Regular.batch {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j) (hp : P ∈ sponsors N C i Δ cut) :
    Batch q.children g w Γ E (postedRow N C i D Δ cut P) where
  nodes := mine (kids Δ cut) (seating N C i) P
  some := fun _ hx => (mem_filter.mp hx).1
  fibre := fiber Δ cut
  subset := fun _ _ _ hz => q.sub (fiber_mem.mp hz).1
  onCurve := fun _ _ => q.toAssignment.fiber_on q.sub
  time := by
    intro J hJ
    change closeTime i N C (seating N C i J)-value 215000 = closeTime i N C P-value 215000
    rw [(mem_filter.mp hJ).2]
  count := by
    intro ht
    apply (q.family_size (D:=D) s P hp ht).trans
    apply sum_le_sum
    intro J _
    rw [Children.samples,q.loss_eq]
    exact le_rfl
  price := le_rfl
def Early (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val z.H ∧ r.sJ ≤ val z.H ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Early72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Early (venue (band h m) i) r

theorem field_of_early (f : Early72) : Field72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn
  exact ⟨(q.batch (D:=plan.terms) s.sel hp).plain s.service,f s cut sel P hp hn⟩
end Atlas71.Physical.Mixed.Numeric
end
end

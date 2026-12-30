import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.RevisedService

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M G h k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {pick : Ideal R → Dual.Family}

structure Allocation (N : Net Ω (Fin 5)) (C : ℕ) {M h e k : ℕ} (plan : Pricing h M e k)
    (L : Layers (value M)) (i j : Bin) (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) where
  remaining : Finset K
  full : remaining = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : ActiveDirections plan.terms (sponsors N C i remaining cut)
    (registerRow N C i (e/1000) remaining cut pick)
  prices : ∀ P ∈ sponsors N C i remaining cut,
    (venue k i).Assessed (registerRow N C i (e/1000) remaining cut pick P)
  moments : FourSources plan.terms N C L i (sponsors N C i remaining cut)
      (registerRow N C i (e/1000) remaining cut pick) →
    ∀ a ∈ (fees k i).lots, WindowRows.serves k i a.slot = false → GridBound (sponsors N C i remaining cut) (registerRow N C i (e/1000) remaining cut pick) a

theorem Allocation.report {plan : Pricing h M e k}
    (alloc : Allocation N C plan L i j g w Γ cut)
    (sel : Assignment N C (gateTime j) g w Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hs : (Settlement.mkFrame M e i j).safe (Settlement.price k i))
    (hk : k ≤ 4) (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) :
    Nonempty (Report N C e k i j Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub : alloc.remaining ⊆ keepOnly N C i Γ cut := alloc.full.subset
  have q : Regular N C i j g w Γ alloc.remaining cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices u hn hh hc _ plan.limit hd (e/1000) alloc.pick
  have reg := q.register (e/1000) alloc.pick s.located.gap
  have src := reg.sources s.survey s.located
    (show Screening plan.terms _ _ from ⟨inv,alloc.active.base,alloc.active.projected⟩)
    (baseProjection.rebate_free (by rw [plan.weakGOne];norm_num))
    (firstProjection.lens.rebate_free (by rw [plan.weakHOne];norm_num))
  have paid := quoted_at hk s.located.row
  have paidCount := q.net_total s plan.limits hs.2.1 alloc.pick
  have debit : remain (940/1000) N C i Γ cut
      (∑ P ∈ sponsors N C i alloc.remaining cut, (registerRow N C i (e/1000) alloc.remaining cut alloc.pick P).N) := by
    unfold remain jobs
    rw [alloc.full] at paidCount ⊢
    exact paidCount
  refine ⟨⟨alloc.remaining,sub,alloc.pick,debit,?_,
    q.quotes s alloc.pick (venue k i) paid.verified paid.ceiling paid.sheet (fun _ hP => (alloc.prices _ hP).classified),?_⟩⟩
  · intro a ha
    by_cases he : WindowRows.serves k i a.slot = true
    · exact WindowRows.receipt (plan.booked i s.located.row) s.survey s.located src reg a ha he
    exact alloc.moments src a ha (Bool.eq_false_iff.mpr he)
  exact fun tag a _ => plan.trim reg s.survey s.located src tag a
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section

def Allocated72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Allocation N ((panel h m).cost h*1000) (pricing72 h m s.high) rows i j g w t cut)

theorem reported (a : Allocated72) : Reported72 := by
  intro g w t h m N rows i j s cut sel
  obtain ⟨r⟩ := a s cut sel
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band; split_ifs <;> decide
  exact r.report sel s.sel s.safe hk s.data ⟨by have := s.low;omega,s.high⟩ s.count
end Atlas71.Physical.Mixed.Numeric
end
end

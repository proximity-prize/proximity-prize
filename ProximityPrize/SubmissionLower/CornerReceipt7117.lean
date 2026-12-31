import ProximityPrize.SubmissionLower.CornerRedeem16
import ProximityPrize.SubmissionLower.CornerPool7117
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (MultiTable MultiBand)
variable {G C k : ℕ} {L : Layers (value 11130545)} {i j : Bin}
variable {m : MManifest} {g0 : MTrail} {extra : MultiTable} {D : MultiBand} {p : Sheet}
variable {N : Net Ω (Fin 5)} {pool : Finset (Ideal R)} {r : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {z : Ideal R → ℚ} {late : Times} {g : ℕ}

theorem poolScreening (h : Screening billCorner pool r) : Screening (poolTerms g) pool r := by
  refine ⟨h.invoices,h.base,?_⟩
  intro P hp hw
  change firstProjection.lens.Screen (poolMotion g) P ∧ (poolMotion g).f * (r P).h ≤ (r P).N
  unfold poolMotion
  split_ifs <;> exact h.projected P hp hw

theorem StampedCorner.full (ok : StampedCorner D m g0 i p) (mass : D.Covers L)
    (s : Selection N G C (14977/1000) L 3000000 (cb0::cornerLane) i j)
    (src : FourSources billCorner N C L i pool r) (reg : Register N C (14977/1000) i pool b r)
    (fifth : FifthCorner L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (a : Lot) (ha : a ∈ p.rate.lots) :
    a.Full pool (fun P => row (r P) (z P) a.slot) := by
  obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := ok.receipt mass s src reg fifth hz a ha
  exact Lot.of_grid hg hm hc

theorem PooledStamp.full (ok : PooledStamp D m g0 i p extra late g) (mass : D.Covers L)
    (s : Selection N G C (14977/1000) L 3000000 (cb0::cornerLane) i j)
    (src : FourSources billCorner N C L i pool r) (reg : Register N C (14977/1000) i pool b r)
    (fifth : FifthCorner L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (screen : Screening billCorner pool r)
    (rebate : firstProjection.lens.PoolRebates (poolMotion g) pool id (fun P => (r P).h))
    (a : Lot) (ha : a ∈ p.rate.lots) :
    a.Full pool (fun P => row (r P) (z P) a.slot) := by
  by_cases h : lateSlot i a = true
  · have aff := List.all_eq_true.mp ok.fees a ha
    simp only [h, if_true] at aff
    obtain ⟨hs,ht⟩ := of_decide_eq_true h
    have timed := reg.poolPlane s.survey s.located (poolScreening (g:=g) screen) rebate
    have hx := expandedCorner s.survey s.located ok.plain.clock
    have base := corner_limits.bound s.located.row src.B reg.stop
    have hh : ∀ P ∈ pool, (r P).h ≤ (r P).H := by
      intro P hp
      unfold Dual.Entry.h
      split
      · exact le_rfl
      exact src.B.nonneg P hp
    refine blockFullM (r:=r) (z:=z) hs ht ⟨src.plane.nonneg,reg.time,reg.stop⟩
      ((sum_le_sum hh).trans base) ?_ ?_ ok.lateRows aff
    · intro v W j hit
      exact ok.plain.boundary hx (reduce_coarseCorner src.B src.plane.nonneg hh) hit
    intro v W idx hit
    obtain ⟨hs,hδ,hδs⟩ := span_limits s.located.valid
    exact MultiTable.poolPay (m:=config i 3) timed rfl hs hδ hδs Ribbon.Store.quartic
      hx (poolTerms g).hv mass ok.lateCards hit
  exact ok.plain.full mass s src reg fifth hz a (List.mem_filter.mpr ⟨ha,by simp [h]⟩)
end Iris71.Certificate.Corridor.Auction.Peak
end

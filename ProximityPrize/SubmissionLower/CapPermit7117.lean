import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.LimitSheet7117
import ProximityPrize.SubmissionLower.MassThree
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def capPanelOf (c : Concert) : QuotePanel := ⟨c.core.sheet,c.stop,c.scripts⟩
def capConcert (c : Concert) (hcap : ℕ) : Concert :=
  { c with core := { c.core with sheet := { c.core.sheet with
    row := if hcap = 0 then (fun j => {c.core.sheet.row j with start := 0}) else (limitSheet c.core.sheet hcap).row } } }

theorem capPos (c : Concert) {hcap : ℕ} (h : hcap ≠ 0) :
    capConcert c hcap = limitConcert c hcap := by
  unfold capConcert
  rw [if_neg h]
  rfl

theorem capJ (c : Concert) (hcap j : ℕ) :
    ((capConcert c hcap).core.sheet.row j).J = (c.core.sheet.row j).J := by
  by_cases h : hcap = 0
  · subst hcap; rfl
  rw [capPos c h]
  exact limitJ _ _ _

theorem capObserved {c : Concert} {e : Entry} {hcap : ℕ} (a : Observed (capPanelOf c) e)
    (he : hcap ≠ 0 → e.family = .full → e.H ≤ hcap) :
    Observed (capPanelOf (capConcert c hcap)) e := by
  by_cases h : hcap = 0
  · subst hcap; exact ⟨a.start,a.stop,a.count,a.ceiling,a.debit,a.pay,a.control,a.degree,a.height,a.other,a.low,a.half,a.plain,a.rows⟩
  rw [capPos c h]
  exact limitObserved a (he h)
end Iris71.Certificate.Corridor.Auction.Peak

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical

def CapPermit (hcap : ℕ) (P : Ideal R) (H : ℚ) :=
  hcap = 0 ∨ H ≤ hcap ∨ (35 ≤ hcap ∧ PlaneEscape P)
variable {hcap : ℕ} {P : Ideal R} {H : ℚ} {r : Entry} {c : Peak.Concert} {v : Family}
theorem CapPermit.free : CapPermit 0 P H := .inl rfl
theorem CapPermit.small (a : PoolCap P H) : CapPermit 35 P H := by
  rcases a with a|a
  · exact .inr (.inl (by simpa using a))
  exact .inr (.inr ⟨le_rfl,a⟩)
theorem CapPermit.medium (a : PoolCap44 P H) : CapPermit 44 P H := by
  rcases a with a|a
  · exact .inr (.inl (by simpa using a))
  exact .inr (.inr ⟨by decide,a⟩)
theorem CapPermit.bound (a : CapPermit hcap P H)
    (hc : PoolCap P H → v = .full → H ≤ 35) :
    hcap ≠ 0 → v = .full → H ≤ hcap := by
  intro h hv
  rcases a.resolve_left h with p|⟨w,e⟩
  · exact p
  exact (hc (.inr e) hv).trans (by exact_mod_cast w)

theorem Measured.capConcert (h : Measured (Peak.capPanelOf c) r) (hcap : ℕ) :
    Measured (Peak.capPanelOf (Peak.capConcert c hcap)) r :=
  ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
end Iris71.Certificate.Corridor.Section

import ProximityPrize.SubmissionLower.Band7059R3650
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Prices7034













set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace Koala7054
open Koala7000.Closing (MiddleWindow3215 low_window_400)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Columns.Range Columns.Rise

namespace Scan401
theorem readyInterval : Works 401 549 264050000000000000 :=
  collectRank d0 401 549 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan401

namespace Scan550
theorem readyInterval : Works 550 699 264050000000000000 :=
  collectRank d0 550 699 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan550

namespace Scan700
theorem readyInterval : Works 700 999 264050000000000000 :=
  collectRank d0 700 999 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan700

namespace Scan1000
theorem readyInterval : Works 1000 1374 264050000000000000 :=
  collectRank d0 1000 1374 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan1000

namespace Scan1375
theorem readyInterval : Works 1375 1799 264050000000000000 :=
  collectRank d0 1375 1799 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan1375

namespace Scan1800
theorem readyInterval : Works 1800 2224 264050000000000000 :=
  collectRank d0 1800 2224 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan1800

namespace Scan2225
theorem readyInterval : Works 2225 2649 264050000000000000 :=
  collectRank d0 2225 2649 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan2225

namespace Scan2650
theorem readyInterval : Works 2650 2974 264050000000000000 :=
  collectRank d0 2650 2974 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan2650

namespace Scan2975
theorem readyInterval : Works 2975 3299 264050000000000000 :=
  collectRank d0 2975 3299 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan2975

namespace Scan3300
theorem readyInterval : Works 3300 3499 264050000000000000 :=
  collectRank d0 3300 3499 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan3300

namespace Scan3500
theorem readyInterval : Works 3500 3649 264050000000000000 :=
  collectRank d0 3500 3649 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan3500

namespace Scan3650
theorem readyInterval : Works 3650 3729 264050000000000000 :=
  collectRank d0 3650 3729 264050000000000000 stops ticket g0ok gate fees tab (by decide +kernel)
end Scan3650

/-- The first 400 overheads use the low-window bound.
The next twelve intervals use the rank estimate and the rest the planar estimate. -/
theorem middle_window (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ F hlo hhi
  change (216:ℤ) ≤ P1.ModelAt.overhead M at hlo
  change (P1.ModelAt.overhead M) ≤ (4351:ℤ) at hhi
  by_cases ha : P1.ModelAt.overhead M ≤ 400
  · exact (low_window_400 u D M Γ F ((by decide : (1:ℤ) ≤ 216).trans hlo) ha).trans (by decide)
  by_cases hc : P1.ModelAt.overhead M ≤ 3729
  · suffices Γ.card ≤ 264050000000000000 from this.trans (by decide)
    by_cases h549 : (P1.ModelAt.overhead M).toNat ≤ 549
    · exact Scan401.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h699 : (P1.ModelAt.overhead M).toNat ≤ 699
    · exact Scan550.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h999 : (P1.ModelAt.overhead M).toNat ≤ 999
    · exact Scan700.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1374 : (P1.ModelAt.overhead M).toNat ≤ 1374
    · exact Scan1000.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1799 : (P1.ModelAt.overhead M).toNat ≤ 1799
    · exact Scan1375.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h2224 : (P1.ModelAt.overhead M).toNat ≤ 2224
    · exact Scan1800.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h2649 : (P1.ModelAt.overhead M).toNat ≤ 2649
    · exact Scan2225.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h2974 : (P1.ModelAt.overhead M).toNat ≤ 2974
    · exact Scan2650.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h3299 : (P1.ModelAt.overhead M).toNat ≤ 3299
    · exact Scan2975.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h3499 : (P1.ModelAt.overhead M).toNat ≤ 3499
    · exact Scan3300.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h3649 : (P1.ModelAt.overhead M).toNat ≤ 3649
    · exact Scan3500.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    exact Scan3650.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩

  exact (Koala7034.last_bound M F (by omega) hhi).trans (by decide)

end Koala7054

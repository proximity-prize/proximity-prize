import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false

namespace Koala7000.MiddleBanks

/-- Donor at the terminal stages. The first degree is 60000 and
the first Hasse order is the third degree of the row. -/
def qRow21 (h : ℕ) : BankRow :=
  if h ≤ 3300 then ⟨114, 155, 48, 48, 21, 20, 125⟩ else
  if h ≤ 3375 then ⟨126, 172, 51, 51, 18, 28, 144⟩ else
  if h ≤ 3450 then ⟨125, 171, 51, 51, 19, 28, 144⟩ else
  if h ≤ 3510 then ⟨125, 171, 51, 51, 18, 28, 144⟩ else
  if h ≤ 3549 then ⟨126, 172, 51, 50, 18, 28, 144⟩ else
  if h ≤ 3569 then ⟨125, 171, 50, 50, 18, 29, 149⟩ else
  ⟨125, 171, 50, 50, 18, 28, 144⟩

/-- Auxiliary donor and the number of Hasse derivatives used in the first seed. -/
def eRow22 (h : ℕ) : BankRow :=
  if h ≤ 1200 then ⟨83, 113, 35, 35, 16, 20, 100⟩ else
  if h ≤ 1275 then ⟨81, 110, 34, 34, 15, 20, 104⟩ else
  if h ≤ 1400 then ⟨81, 110, 34, 34, 15, 22, 91⟩ else
  if h ≤ 1480 then ⟨74, 101, 31, 31, 14, 16, 83⟩ else
  if h ≤ 1560 then ⟨77, 104, 32, 32, 15, 16, 84⟩ else
  if h ≤ 1660 then ⟨74, 101, 32, 32, 15, 18, 93⟩ else
  if h ≤ 1780 then ⟨70, 95, 29, 29, 13, 18, 94⟩ else
  if h ≤ 1940 then ⟨72, 98, 30, 30, 13, 18, 94⟩ else
  if h ≤ 2110 then ⟨77, 104, 32, 32, 14, 20, 82⟩ else
  if h ≤ 2280 then ⟨70, 95, 29, 29, 12, 20, 83⟩ else
  if h ≤ 2365 then ⟨61, 83, 26, 26, 12, 16, 83⟩ else
  if h ≤ 2450 then ⟨61, 83, 25, 25, 11, 16, 83⟩ else
  if h ≤ 2550 then ⟨61, 83, 25, 25, 11, 16, 101⟩ else
  if h ≤ 2700 then ⟨57, 77, 23, 23, 11, 16, 101⟩ else
  if h ≤ 2830 then ⟨57, 77, 23, 23, 10, 16, 92⟩ else
  if h ≤ 2960 then ⟨50, 68, 21, 21, 10, 12, 85⟩ else
  if h ≤ 3080 then ⟨50, 68, 20, 20, 8, 12, 87⟩ else
  if h ≤ 3200 then ⟨48, 65, 19, 19, 9, 12, 95⟩ else
  if h ≤ 3300 then ⟨50, 68, 20, 20, 9, 12, 100⟩ else
  if h ≤ 3375 then ⟨75, 103, 29, 29, 10, 12, 116⟩ else
  if h ≤ 3450 then ⟨73, 100, 29, 29, 10, 12, 116⟩ else
  if h ≤ 3510 then ⟨75, 103, 28, 28, 10, 12, 116⟩ else
  if h ≤ 3549 then ⟨72, 99, 28, 28, 10, 12, 116⟩ else
  if h ≤ 3569 then ⟨72, 98, 28, 28, 10, 12, 116⟩ else
  ⟨71, 97, 28, 28, 10, 12, 116⟩

def eOrder22 (h : ℕ) : ℕ :=
  if h ≤ 1275 then 2 else
  if h ≤ 1480 then 1 else
  if h ≤ 1660 then 2 else
  if h ≤ 1780 then 1 else
  if h ≤ 2110 then 2 else
  if h ≤ 2450 then 1 else
  if h ≤ 2550 then 2 else
  if h ≤ 3200 then 1 else
  if h ≤ 3300 then 2 else
  10

end Koala7000.MiddleBanks

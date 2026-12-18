import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false

namespace Koala7000.MiddleBanks

def qRow21 (h : ℕ) : BankRow :=
  if h ≤ 2550 then ⟨114, 155, 48, 48, 21, 20, 130⟩ else
  if h ≤ 3200 then ⟨114, 155, 48, 48, 21, 20, 127⟩ else
  if h ≤ 3300 then ⟨110, 150, 46, 46, 18, 20, 122⟩ else
  if h ≤ 3375 then ⟨130, 178, 52, 52, 19, 28, 144⟩ else
  if h ≤ 3549 then ⟨128, 175, 52, 52, 19, 28, 144⟩ else
  if h ≤ 3569 then ⟨127, 173, 52, 52, 19, 29, 149⟩ else
  ⟨127, 174, 52, 52, 19, 28, 144⟩

def eRow22 (h : ℕ) : BankRow :=
  if h ≤ 1200 then ⟨82, 112, 35, 35, 16, 24, 97⟩ else
  if h ≤ 1275 then ⟨83, 113, 35, 35, 16, 20, 83⟩ else
  if h ≤ 1400 then ⟨81, 110, 35, 35, 16, 21, 86⟩ else
  if h ≤ 1480 then ⟨80, 109, 34, 34, 15, 18, 75⟩ else
  if h ≤ 1560 then ⟨78, 106, 34, 34, 16, 17, 71⟩ else
  if h ≤ 1660 then ⟨77, 105, 33, 33, 15, 18, 74⟩ else
  if h ≤ 1780 then ⟨88, 120, 37, 37, 17, 20, 83⟩ else
  if h ≤ 1940 then ⟨88, 120, 37, 37, 17, 18, 75⟩ else
  if h ≤ 2110 then ⟨78, 106, 33, 33, 15, 15, 79⟩ else
  if h ≤ 2280 then ⟨76, 104, 32, 32, 15, 15, 79⟩ else
  if h ≤ 2365 then ⟨75, 102, 31, 31, 14, 15, 79⟩ else
  if h ≤ 2450 then ⟨73, 99, 31, 31, 14, 16, 84⟩ else
  if h ≤ 2550 then ⟨73, 100, 30, 30, 14, 16, 84⟩ else
  if h ≤ 2700 then ⟨52, 71, 20, 20, 9, 12, 77⟩ else
  if h ≤ 2830 then ⟨52, 71, 20, 20, 9, 12, 70⟩ else
  if h ≤ 2960 then ⟨52, 71, 21, 21, 10, 16, 83⟩ else
  if h ≤ 3080 then ⟨49, 67, 20, 20, 9, 16, 96⟩ else
  if h ≤ 3200 then ⟨49, 67, 19, 19, 8, 16, 100⟩ else
  if h ≤ 3300 then ⟨48, 65, 19, 19, 9, 12, 89⟩ else
  if h ≤ 3375 then ⟨48, 65, 19, 19, 9, 12, 84⟩ else
  if h ≤ 3450 then ⟨49, 67, 19, 19, 8, 13, 86⟩ else
  if h ≤ 3510 then ⟨47, 64, 19, 19, 9, 13, 90⟩ else
  if h ≤ 3549 then ⟨50, 68, 20, 20, 9, 13, 97⟩ else
  if h ≤ 3569 then ⟨45, 62, 17, 17, 8, 12, 103⟩ else
  ⟨50, 68, 20, 20, 9, 13, 94⟩

def eOrder22 (h : ℕ) : ℕ :=
  if h ≤ 1200 then 0 else
  if h ≤ 1275 then 1 else
  if h ≤ 1400 then 1 else
  if h ≤ 1480 then 1 else
  if h ≤ 1560 then 1 else
  if h ≤ 1660 then 1 else
  if h ≤ 1780 then 4 else
  if h ≤ 1940 then 4 else
  if h ≤ 2110 then 4 else
  if h ≤ 2280 then 4 else
  if h ≤ 2365 then 4 else
  if h ≤ 2450 then 4 else
  if h ≤ 2550 then 4 else
  if h ≤ 2700 then 0 else
  if h ≤ 2830 then 0 else
  if h ≤ 2960 then 0 else
  if h ≤ 3080 then 0 else
  if h ≤ 3200 then 0 else
  if h ≤ 3300 then 1 else
  if h ≤ 3375 then 1 else
  if h ≤ 3450 then 1 else
  if h ≤ 3510 then 1 else
  if h ≤ 3549 then 2 else
  if h ≤ 3569 then 1 else
  2

end Koala7000.MiddleBanks

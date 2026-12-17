import ProximityPrize.SubmissionLower.Bank99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

def fast99 (b j u:ℕ) := Contact83TaperBudget.sumRange (fun k => mixedCost b j u (1+k)) 1150
theorem fast_eq99 (b j u:ℕ): payment99 b j u = fast99 b j u:= by
  unfold payment99 fast99
  rw [Contact83TaperBudget.sumRange_eq]

def fixedB99 (i:ℕ):= if i=1 then 102 else if i=2 then 108 else if i=3 then 111 else if i=4 then 113 else if i=5 then 115 else 67
def fixedJ99 (i:ℕ):= if i=1 then 28 else if i=2 then 30 else if i=3 then 31 else if i=4 then 32 else if i=5 then 32 else 18

def maxU99:ℕ→ℕ→ℕ
  | 0,1 => 13
  | 0,2 => 11
  | 0,3 => 9
  | 0,4 => 7
  | 0,5 => 4
  | 1,1 => 29
  | 1,2 => 28
  | 1,3 => 27
  | 1,4 => 26
  | 1,5 => 24
  | 1,6 => 23
  | 1,7 => 21
  | 1,8 => 18
  | 1,9 => 16
  | 1,10 => 13
  | 1,11 => 10
  | 1,12 => 7
  | 1,13 => 4
  | 1,14 => 1
  | 2,1 => 32
  | 2,2 => 31
  | 2,3 => 30
  | 2,4 => 28
  | 2,5 => 27
  | 2,6 => 26
  | 2,7 => 24
  | 2,8 => 22
  | 2,9 => 19
  | 2,10 => 17
  | 2,11 => 14
  | 2,12 => 11
  | 2,13 => 8
  | 2,14 => 5
  | 2,15 => 3
  | 3,1 => 33
  | 3,2 => 32
  | 3,3 => 31
  | 3,4 => 30
  | 3,5 => 29
  | 3,6 => 27
  | 3,7 => 25
  | 3,8 => 24
  | 3,9 => 21
  | 3,10 => 19
  | 3,11 => 16
  | 3,12 => 13
  | 3,13 => 11
  | 3,14 => 8
  | 3,15 => 5
  | 3,16 => 3
  | 4,1 => 34
  | 4,2 => 33
  | 4,3 => 32
  | 4,4 => 31
  | 4,5 => 29
  | 4,6 => 28
  | 4,7 => 26
  | 4,8 => 25
  | 4,9 => 22
  | 4,10 => 20
  | 4,11 => 17
  | 4,12 => 15
  | 4,13 => 12
  | 4,14 => 9
  | 4,15 => 7
  | 4,16 => 4
  | 4,17 => 2
  | 5,1 => 35
  | 5,2 => 34
  | 5,3 => 33
  | 5,4 => 31
  | 5,5 => 30
  | 5,6 => 29
  | 5,7 => 27
  | 5,8 => 25
  | 5,9 => 23
  | 5,10 => 21
  | 5,11 => 18
  | 5,12 => 16
  | 5,13 => 13
  | 5,14 => 10
  | 5,15 => 8
  | 5,16 => 5
  | 5,17 => 3
  | _,_ => 0
abbrev conditions99 (a u i r n c t:ℕ) :=
  1 ≤ i ∧ i ≤ 5 ∧ 0 < r ∧ K99 i ≤ r*n ∧
  176132545+(6820*u+a*15205)*n ≤ largeMax99 i ∧
  59558500+(2300*u+2*15205)*n ≤ largeIdx99 i ∧
  Accepted t c ∧ t+48447*(r-1) < 903324512 ∧
  fast99 (a-1) 2 u ≤ c ∧
  fast99 (a-1) 4 (u+1) ≤ req99 i ∧
  fast99 (a-1) 3 (u+1+(88-fixedJ99 i)/3) ≤ req99 i

def Ticket99 (a u:ℕ) : Prop :=
  ∃ i r n c t, conditions99 a u i r n c t ∧
   ∀ B:ℕ,1≤B → B≤17 → fixedB99 i + 2*(B-a)*(maxU99 i B-u)≤342

end Koala6980.Height2415
end

import ProximityPrize.SubmissionLower.JetFund
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false

namespace Aster71.Bevel
open Finset
def Stipend.tallMet{ι:Type} [Fintype ι](T:Stipend)(L h:ℕ)(μ:ι→ℕ):=
 ∀M,T.floorAt M≤(∑i,Vault.work M (μ i))+Vault.level M L+T.depthAt M*(1091-h)

end Aster71.Bevel
namespace Aster71.Step14
open Bevel Swell
def Info.tallCommon(k:Info)(M:ℕ):=
 if 23≤M then (if k.gap=1 then 2*Vault.pairOrder M*178305-132162 else 0)
 else if k.gap=1 then M*178305 else 0

def Info.tallSummit(k:Info)(g M:ℕ):=
 if k.parity=1 then
  if k.b=7∧g=3∧M=5 then 1052296 else if M=8 then 1577224 else if M=10 then 1843728 else 0
 else if k.parity=2 then
  if M=7 then 1441781 else if M=9 then 1707206 else 0
 else 0

def Info.tallSlope(k:Info)(g M:ℕ):=
 if 7≤k.b∧k.b≤14∧4≤g∧k.b-3=M then 262144+(k.b-1)*132052 else 0

def Info.tallDepth(k:Info)(M:ℕ):=
 if M=17∨M=16∨M=15 then 22 else
 if k.family=1∧k.parity=1∧M=10 then 8 else
 if k.family=1∧k.parity=2∧M=10 then 6 else
 if k.family=1∧k.parity=1∧M=8 then 4 else
 if k.family=1∧k.parity=2∧M=9 then 3 else 0

def Info.tallFund(k:Info)(g:ℕ):Stipend:=
 ⟨fun M=>
  if 23≤M then k.tallCommon M else
  if M=17 then (if k.family=1∧k.parity=1∧k.b≤13 then 1887000 else 0) else
  if M=16 then (if k.family=1∧k.parity=2∧k.b≤13∧k.r=3 then 1805200 else 0) else
  if M=15 then (if k.family=1∧k.parity=2∧k.b≤13∧(k.b+g≤16∨k.b≤12) then 1804200 else 0) else
  if 18≤M then 0 else
  max (k.tallCommon M) (if k.family=2 then
   (if k.u=7∧k.b≤13∧M=10 then 1754889 else 0) else if k.family=1 then
   max (k.linear M) (max (k.tallSummit g M) (k.tallSlope g M)) else k.crest g M),
  k.tallDepth⟩

end Aster71.Step14

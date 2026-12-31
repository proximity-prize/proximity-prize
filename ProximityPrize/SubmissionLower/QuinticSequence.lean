import ProximityPrize.SubmissionLower.QuinticCut1N0
import ProximityPrize.SubmissionLower.QuinticCut1N1
import ProximityPrize.SubmissionLower.QuinticCut1N2
import ProximityPrize.SubmissionLower.QuinticCut2N0
import ProximityPrize.SubmissionLower.QuinticCut2N1
import ProximityPrize.SubmissionLower.QuinticCut3N0
import ProximityPrize.SubmissionLower.QuinticCut3N1
import ProximityPrize.SubmissionLower.QuinticCut3N2
import ProximityPrize.SubmissionLower.QuinticCut4N0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record1(i:Bin):Docket:=
 if i.lo=2500 then record1_1 else
 if i.lo=3700 then record1_2 else
 if i.lo=4500 then record1_3 else
 if i.lo=5000 then record1_4 else
 if i.lo=5400 then record1_5 else
 if i.lo=5700 then n4dx else
 if i.lo=6000 then n4dy else
 if i.lo=6300 then n4dz else
 if i.lo=6600 then n4dA else
 if i.lo=6900 then n4du else
 if i.lo=7200 then n4dv else
 if i.lo=7500 then n4dw else
 record1_0
def record2(i:Bin):Docket:=
 if i.lo=2500 then n4dC else
 if i.lo=3700 then n4dE else
 if i.lo=4500 then n4dF else
 if i.lo=5000 then n4dG else
 if i.lo=5400 then n4dH else
 if i.lo=5700 then n4dI else
 if i.lo=6000 then n4dJ else
 if i.lo=6300 then n4dK else
 if i.lo=6600 then n4dL else
 if i.lo=6900 then n4dD else
 n4dB
def record3(i:Bin):Docket:=
 if i.lo=2500 then n4dN else
 if i.lo=3700 then n4dR else
 if i.lo=4500 then n4dS else
 if i.lo=5000 then n4dT else
 if i.lo=5400 then n4dU else
 if i.lo=5700 then n4dV else
 if i.lo=6000 then n4dW else
 if i.lo=6300 then n4dX else
 if i.lo=6600 then n4dY else
 if i.lo=6900 then n4dO else
 if i.lo=7200 then n4dP else
 if i.lo=7500 then n4dQ else
 n4dM
def record4(_:Bin):Docket:=n4dZ
def book72(k:ℕ):=match k with
 | 0=>record1
 | 1=>record1
 | 2=>record2
 | 3=>record3
 | _=>record4
theorem ordered0:∀i∈Settlement.lane 0,(book72 0 i).ok 0 11912438 i Interval.bill0=true:=
 fun _ h=>by simp[Settlement.lane] at h
theorem ordered1:∀i∈Settlement.lane 1,(book72 1 i).ok 1 12176043 i Interval.bill1=true:=
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_0) aligned1_0 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_1) aligned1_1 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_2) aligned1_2 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_3) aligned1_3 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_4) aligned1_4 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_5) aligned1_5 <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_6) n0dA <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_7) n0dB <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_8) n0dC <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_9) n0dD <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_10) n0dx <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_11) n0dy <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_12) n0dz <|
 (by simp)
theorem ordered2:∀i∈Settlement.lane 2,(book72 2 i).ok 2 12559854 i Interval.bill2=true:=
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_0) n0dE <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_1) n0dF <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_2) n0dH <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_3) n0dI <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_4) n0dJ <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_5) n0dK <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_6) n0dL <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_7) n0dM <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_8) n0dN <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_9) n0dO <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_10) n0dG <|
 (by simp)
theorem ordered3:∀i∈Settlement.lane 3,(book72 3 i).ok 3 12113000 i Interval.bill3=true:=
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_0) n0dP <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_1) n0dQ <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_2) n0dU <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_3) n0dV <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_4) n0dW <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_5) n0dX <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_6) n0dY <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_7) n0dZ <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_8) n0d0 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_9) n0d1 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_10) n0dR <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_11) n0dS <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_12) n0dT <|
 (by simp)
theorem ordered4:∀i∈Settlement.lane 4,(book72 4 i).ok 4 13706000 i Interval.bill4=true:=
 Docket.push (k:=4) (M:=13706000) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) n0d2 <|
 (by simp[lane4])
end Iris71.Certificate.Corridor.Auction

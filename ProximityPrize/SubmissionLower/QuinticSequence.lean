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
 if i.lo=2500 then naw0 else
 if i.lo=3700 then naw4 else
 if i.lo=4500 then naw5 else
 if i.lo=5000 then naw6 else
 if i.lo=5400 then naw7 else
 if i.lo=5700 then naw8 else
 if i.lo=6000 then naw9 else
 if i.lo=6300 then nax0 else
 if i.lo=6600 then nax1 else
 if i.lo=6900 then naw1 else
 if i.lo=7200 then naw2 else
 if i.lo=7500 then naw3 else
 nav9
def record2(i:Bin):Docket:=
 if i.lo=2500 then nax3 else
 if i.lo=3700 then nax5 else
 if i.lo=4500 then nax6 else
 if i.lo=5000 then nax7 else
 if i.lo=5400 then nax8 else
 if i.lo=5700 then nax9 else
 if i.lo=6000 then nay0 else
 if i.lo=6300 then nay1 else
 if i.lo=6600 then nay2 else
 if i.lo=6900 then nax4 else
 nax2
def record3(i:Bin):Docket:=
 if i.lo=2500 then nay4 else
 if i.lo=3700 then nay8 else
 if i.lo=4500 then nay9 else
 if i.lo=5000 then naz0 else
 if i.lo=5400 then naz1 else
 if i.lo=5700 then naz2 else
 if i.lo=6000 then naz3 else
 if i.lo=6300 then naz4 else
 if i.lo=6600 then naz5 else
 if i.lo=6900 then nay5 else
 if i.lo=7200 then nay6 else
 if i.lo=7500 then nay7 else
 nay3
def record4(_:Bin):Docket:=naz6
def book72(k:ℕ):=match k with
 | 0=>record1
 | 1=>record1
 | 2=>record2
 | 3=>record3
 | _=>record4
theorem ordered0:∀i∈Settlement.lane 0,(book72 0 i).ok 0 11912438 i Interval.bill0=true:=
 fun _ h=>by simp[Settlement.lane] at h
theorem ordered1:∀i∈Settlement.lane 1,(book72 1 i).ok 1 12176043 i Interval.bill1=true:=
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_0) nf9H <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_1) nf9I <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_2) nf9M <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_3) nf9N <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_4) nf9O <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_5) nf9P <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_6) nf9Q <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_7) nf9R <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_8) nf9S <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_9) nf9T <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_10) nf9J <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_11) nf9K <|
 Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_12) nf9L <|
 (by simp)
theorem ordered2:∀i∈Settlement.lane 2,(book72 2 i).ok 2 12559854 i Interval.bill2=true:=
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_0) nf9U <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_1) nf9V <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_2) nf9X <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_3) nf9Y <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_4) nf9Z <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_5) nf90 <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_6) nf91 <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_7) nf92 <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_8) nf93 <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_9) nf94 <|
 Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_10) nf9W <|
 (by simp)
theorem ordered3:∀i∈Settlement.lane 3,(book72 3 i).ok 3 12113000 i Interval.bill3=true:=
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_0) nf95 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_1) nf96 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_2) nga0 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_3) nga1 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_4) nga2 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_5) nga3 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_6) nga4 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_7) nga5 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_8) nga6 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_9) nga7 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_10) nf97 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_11) nf98 <|
 Docket.push (k:=3) (M:=12113000) (D:=Interval.bill3) (y:=book72 3) (i:=b3_12) nf99 <|
 (by simp)
theorem ordered4:∀i∈Settlement.lane 4,(book72 4 i).ok 4 13706000 i Interval.bill4=true:=
 Docket.push (k:=4) (M:=13706000) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) nga8 <|
 (by simp[lane4])
end Iris71.Certificate.Corridor.Auction

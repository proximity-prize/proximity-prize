import ProximityPrize.SubmissionBinaryLower.PointF1665
import ProximityPrize.SubmissionBinaryLower.PointA1665
import ProximityPrize.SubmissionBinaryLower.PointP1665
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Fits60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
/- The second valuation is summed on the same sites as the first.
   Its coefficients of the three degrees discarded below are nonpositive. -/
theorem ledgerF65_of (h:Witness53 .f 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerF65 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,pointF1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerF65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem ledgerA65_of (h:Witness53 .a 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerA65 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨488259969,244130124,-229167493,100000200,89395055,-54735020,-29262109,0,36387816,50,0,30066463,-83726257,18102465,7629055,2651324,3017074⟩ ⟨by decide,by decide,by decide,pointA1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerA65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem ledgerP65_of (h:Witness53 .p 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerP65 R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,pointP1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerP65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

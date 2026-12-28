import ProximityPrize.SubmissionBinaryLower.PointF1665
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
/- The second valuation is summed on the same sites as the first.
   Its coefficients of the three degrees discarded below are nonpositive. -/
theorem uCSK (h:upH .f 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    uAF4 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,uC7R⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold uAF4
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem uCSL (h:upH .p 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    u7e R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,uC7V⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold u7e
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.ube.ubf

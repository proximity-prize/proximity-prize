import ProximityPrize.SubmissionBinaryLower.PointF1665
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
theorem Kba (h:upH .f 16 db dt back δ R z K U y low b v a)
  (a7:0<=db) (a8:0<=dt) (δ0:0<=δ):
  JoW R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,Kbj⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[klB] at fee
 unfold JoW
 linarith only[a7,a8,δ0,band.cap,band.cc,band.xx,fee,row]
theorem Kbb (h:upH .p 16 db dt back δ R z K U y low b v a)
  (a7:0<=db) (a8:0<=dt) (δ0:0<=δ):
  u7e R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,Kbk⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[klB] at fee
 unfold u7e
 linarith only[a7,a8,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.ube.ubf

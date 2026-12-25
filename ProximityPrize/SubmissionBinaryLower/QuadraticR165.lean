import ProximityPrize.SubmissionBinaryLower.QuadraticR1Cert065
import ProximityPrize.SubmissionBinaryLower.QuadraticR1Cert165
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
set_option linter.unusedSimpArgs false
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
theorem a1_000 (p:K[X]) (dp:p.natDegree≤4):act U1 (p)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p)=
  (shiftP p*prod ψ []) by
   simp only[prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_001 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*l)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z001:=get_checked b1_001 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l)=
  C (l)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [low5]) by
   simp only[l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_002 (p:K[X]) (dp:p.natDegree≤4):act U1 (p*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l2)=
  C (l2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq low5)]) by
   simp only[l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_003 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*l*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z001:=get_checked b1_001 p (by omega) (by decide)
 have z003:=get_checked b1_003 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l*l2)=
  C (l*l2)*(shiftP p*prod ψ [])+
  C (l)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [low5])+
  (shiftP p*prod ψ [low5,(sq low5)]) by
   simp only[l,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,z002,z003,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_004 (p:K[X]) (dp:p.natDegree≤4):act U1 (p*l4)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z004:=get_checked b1_004 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l4)=
  C (l4)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq (sq low5))]) by
   simp only[l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_010 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*h)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z010:=get_checked b1_010 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h)=
  C (h)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [lower65]) by
   simp only[h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_012 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*h*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z010:=get_checked b1_010 p (by omega) (by decide)
 have z012:=get_checked b1_012 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h*l2)=
  C (h*l2)*(shiftP p*prod ψ [])+
  C (h)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [lower65])+
  (shiftP p*prod ψ [lower65,(sq low5)]) by
   simp only[h,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z010,z012,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_020 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*h2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z020:=get_checked b1_020 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2)=
  C (h2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq lower65)]) by
   simp only[h2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z020,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_022 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*h2*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z020:=get_checked b1_020 p (by omega) (by decide)
 have z022:=get_checked b1_022 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2*l2)=
  C (h2*l2)*(shiftP p*prod ψ [])+
  C (h2)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [(sq lower65)])+
  (shiftP p*prod ψ [(sq lower65),(sq low5)]) by
   simp only[h2,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z020,z022,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_100 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H)=
  C (H)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [upper65]) by
   simp only[H,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z100,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_101 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H*l)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z001:=get_checked b1_001 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 have z101:=get_checked b1_101 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l)=
  C (H*l)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [low5])+
  C (l)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,low5]) by
   simp only[H,l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,z100,z101,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_102 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 have z102:=get_checked b1_102 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l2)=
  C (H*l2)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,(sq low5)]) by
   simp only[H,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z100,z102,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_103 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H*l*l2)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z001:=get_checked b1_001 p (by omega) (by decide)
 have z003:=get_checked b1_003 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 have z102:=get_checked b1_102 p (by omega) (by decide)
 have z101:=get_checked b1_101 p (by omega) (by decide)
 have z103:=get_checked b1_103 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l*l2)=
  C (H*l*l2)*(shiftP p*prod ψ [])+
  C (H*l)*(shiftP p*prod ψ [(sq low5)])+
  C (H*l2)*(shiftP p*prod ψ [low5])+
  C (H)*(shiftP p*prod ψ [low5,(sq low5)])+
  C (l*l2)*(shiftP p*prod ψ [upper65])+
  C (l)*(shiftP p*prod ψ [upper65,(sq low5)])+
  C (l2)*(shiftP p*prod ψ [upper65,low5])+
  (shiftP p*prod ψ [upper65,low5,(sq low5)]) by
   simp only[H,l,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,z002,z003,z100,z101,z102,z103,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_110 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H*h)=0:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z010:=get_checked b1_010 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 have z110:=get_checked b1_110 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h)=
  C (H*h)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [lower65])+
  C (h)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,lower65]) by
   simp only[H,h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,z100,z110,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a1_112 (p:K[X]) (dp:p.natDegree≤3):act U1 (p*H*h*l2)=p:=by
 have z000:=get_checked b1_000 p (by omega) (by decide)
 have z002:=get_checked b1_002 p (by omega) (by decide)
 have z010:=get_checked b1_010 p (by omega) (by decide)
 have z012:=get_checked b1_012 p (by omega) (by decide)
 have z100:=get_checked b1_100 p (by omega) (by decide)
 have z102:=get_checked b1_102 p (by omega) (by decide)
 have z110:=get_checked b1_110 p (by omega) (by decide)
 have z112:=get_checked b1_112 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h*l2)=
  C (H*h*l2)*(shiftP p*prod ψ [])+
  C (H*h)*(shiftP p*prod ψ [(sq low5)])+
  C (H*l2)*(shiftP p*prod ψ [lower65])+
  C (H)*(shiftP p*prod ψ [lower65,(sq low5)])+
  C (h*l2)*(shiftP p*prod ψ [upper65])+
  C (h)*(shiftP p*prod ψ [upper65,(sq low5)])+
  C (l2)*(shiftP p*prod ψ [upper65,lower65])+
  (shiftP p*prod ψ [upper65,lower65,(sq low5)]) by
   simp only[H,h,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z010,z012,z100,z102,z110,z112,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65

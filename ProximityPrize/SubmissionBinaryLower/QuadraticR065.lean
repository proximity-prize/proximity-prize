import ProximityPrize.SubmissionBinaryLower.QuadraticR0Cert065
import ProximityPrize.SubmissionBinaryLower.QuadraticR0Cert165
import ProximityPrize.SubmissionBinaryLower.QuadraticR0Cert265
import ProximityPrize.SubmissionBinaryLower.QuadraticR0Cert365
import ProximityPrize.SubmissionBinaryLower.QuadraticR0Cert465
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
theorem a0_000 (p:K[X]) (dp:p.natDegree≤4):act U0 (p)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p)=
  (shiftP p*prod ψ []) by
   simp only[prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_001 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*l)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z001:=get_checked b0_001 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l)=
  C (l)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [low5]) by
   simp only[l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_002 (p:K[X]) (dp:p.natDegree≤4):act U0 (p*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l2)=
  C (l2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq low5)]) by
   simp only[l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_003 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*l*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z001:=get_checked b0_001 p (by omega) (by decide)
 have z003:=get_checked b0_003 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l*l2)=
  C (l*l2)*(shiftP p*prod ψ [])+
  C (l)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [low5])+
  (shiftP p*prod ψ [low5,(sq low5)]) by
   simp only[l,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,z002,z003,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_004 (p:K[X]) (dp:p.natDegree≤4):act U0 (p*l4)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l4)=
  C (l4)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq (sq low5))]) by
   simp only[l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_010 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h)=
  C (h)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [lower65]) by
   simp only[h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_012 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 have z012:=get_checked b0_012 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h*l2)=
  C (h*l2)*(shiftP p*prod ψ [])+
  C (h)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [lower65])+
  (shiftP p*prod ψ [lower65,(sq low5)]) by
   simp only[h,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z010,z012,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_014 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h*l4)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 have z014:=get_checked b0_014 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h*l4)=
  C (h*l4)*(shiftP p*prod ψ [])+
  C (h)*(shiftP p*prod ψ [(sq (sq low5))])+
  C (l4)*(shiftP p*prod ψ [lower65])+
  (shiftP p*prod ψ [lower65,(sq (sq low5))]) by
   simp only[h,l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,z010,z014,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_020 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2)=
  C (h2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq lower65)]) by
   simp only[h2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z020,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_022 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h2*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 have z022:=get_checked b0_022 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2*l2)=
  C (h2*l2)*(shiftP p*prod ψ [])+
  C (h2)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [(sq lower65)])+
  (shiftP p*prod ψ [(sq lower65),(sq low5)]) by
   simp only[h2,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z020,z022,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_024 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*h2*l4)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 have z024:=get_checked b0_024 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2*l4)=
  C (h2*l4)*(shiftP p*prod ψ [])+
  C (h2)*(shiftP p*prod ψ [(sq (sq low5))])+
  C (l4)*(shiftP p*prod ψ [(sq lower65)])+
  (shiftP p*prod ψ [(sq lower65),(sq (sq low5))]) by
   simp only[h2,l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,z020,z024,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_100 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H)=
  C (H)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [upper65]) by
   simp only[H,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z100,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_101 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*l)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z001:=get_checked b0_001 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z101:=get_checked b0_101 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l)=
  C (H*l)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [low5])+
  C (l)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,low5]) by
   simp only[H,l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,z100,z101,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_102 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z102:=get_checked b0_102 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l2)=
  C (H*l2)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [(sq low5)])+
  C (l2)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,(sq low5)]) by
   simp only[H,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z100,z102,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_103 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*l*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z001:=get_checked b0_001 p (by omega) (by decide)
 have z003:=get_checked b0_003 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z102:=get_checked b0_102 p (by omega) (by decide)
 have z101:=get_checked b0_101 p (by omega) (by decide)
 have z103:=get_checked b0_103 p (by omega) (by decide)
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
theorem a0_104 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*l4)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z104:=get_checked b0_104 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*l4)=
  C (H*l4)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [(sq (sq low5))])+
  C (l4)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,(sq (sq low5))]) by
   simp only[H,l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,z100,z104,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_110 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z110:=get_checked b0_110 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h)=
  C (H*h)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [lower65])+
  C (h)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,lower65]) by
   simp only[H,h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,z100,z110,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_112 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 have z012:=get_checked b0_012 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z102:=get_checked b0_102 p (by omega) (by decide)
 have z110:=get_checked b0_110 p (by omega) (by decide)
 have z112:=get_checked b0_112 p (by omega) (by decide)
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
theorem a0_114 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h*l4)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 have z010:=get_checked b0_010 p (by omega) (by decide)
 have z014:=get_checked b0_014 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z104:=get_checked b0_104 p (by omega) (by decide)
 have z110:=get_checked b0_110 p (by omega) (by decide)
 have z114:=get_checked b0_114 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h*l4)=
  C (H*h*l4)*(shiftP p*prod ψ [])+
  C (H*h)*(shiftP p*prod ψ [(sq (sq low5))])+
  C (H*l4)*(shiftP p*prod ψ [lower65])+
  C (H)*(shiftP p*prod ψ [lower65,(sq (sq low5))])+
  C (h*l4)*(shiftP p*prod ψ [upper65])+
  C (h)*(shiftP p*prod ψ [upper65,(sq (sq low5))])+
  C (l4)*(shiftP p*prod ψ [upper65,lower65])+
  (shiftP p*prod ψ [upper65,lower65,(sq (sq low5))]) by
   simp only[H,h,l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,z010,z014,z100,z104,z110,z114,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_120 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z120:=get_checked b0_120 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h2)=
  C (H*h2)*(shiftP p*prod ψ [])+
  C (H)*(shiftP p*prod ψ [(sq lower65)])+
  C (h2)*(shiftP p*prod ψ [upper65])+
  (shiftP p*prod ψ [upper65,(sq lower65)]) by
   simp only[H,h2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z020,z100,z120,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_122 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h2*l2)=0:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z002:=get_checked b0_002 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 have z022:=get_checked b0_022 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z102:=get_checked b0_102 p (by omega) (by decide)
 have z120:=get_checked b0_120 p (by omega) (by decide)
 have z122:=get_checked b0_122 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h2*l2)=
  C (H*h2*l2)*(shiftP p*prod ψ [])+
  C (H*h2)*(shiftP p*prod ψ [(sq low5)])+
  C (H*l2)*(shiftP p*prod ψ [(sq lower65)])+
  C (H)*(shiftP p*prod ψ [(sq lower65),(sq low5)])+
  C (h2*l2)*(shiftP p*prod ψ [upper65])+
  C (h2)*(shiftP p*prod ψ [upper65,(sq low5)])+
  C (l2)*(shiftP p*prod ψ [upper65,(sq lower65)])+
  (shiftP p*prod ψ [upper65,(sq lower65),(sq low5)]) by
   simp only[H,h2,l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,z020,z022,z100,z102,z120,z122,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a0_124 (p:K[X]) (dp:p.natDegree≤3):act U0 (p*H*h2*l4)=p:=by
 have z000:=get_checked b0_000 p (by omega) (by decide)
 have z004:=get_checked b0_004 p (by omega) (by decide)
 have z020:=get_checked b0_020 p (by omega) (by decide)
 have z024:=get_checked b0_024 p (by omega) (by decide)
 have z100:=get_checked b0_100 p (by omega) (by decide)
 have z104:=get_checked b0_104 p (by omega) (by decide)
 have z120:=get_checked b0_120 p (by omega) (by decide)
 have z124:=get_checked b0_124 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H*h2*l4)=
  C (H*h2*l4)*(shiftP p*prod ψ [])+
  C (H*h2)*(shiftP p*prod ψ [(sq (sq low5))])+
  C (H*l4)*(shiftP p*prod ψ [(sq lower65)])+
  C (H)*(shiftP p*prod ψ [(sq lower65),(sq (sq low5))])+
  C (h2*l4)*(shiftP p*prod ψ [upper65])+
  C (h2)*(shiftP p*prod ψ [upper65,(sq (sq low5))])+
  C (l4)*(shiftP p*prod ψ [upper65,(sq lower65)])+
  (shiftP p*prod ψ [upper65,(sq lower65),(sq (sq low5))]) by
   simp only[H,h2,l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,z020,z024,z100,z104,z120,z124,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65

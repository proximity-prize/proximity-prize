import ProximityPrize.SubmissionBinaryLower.QuadraticFixed65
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
def U3:Code:=[(66,(elt 1779048771951748499)),(64,(elt 12906389764533649746)),(34,(elt 1481938754809740500)),(32,(elt 16629659160471921737)),(18,(elt 13591283999660236282)),(16,(elt 1663495571866519515)),(10,(elt 161425602014490341)),(8,(elt 1813279430709766758)),(6,(elt 10838974149775123600)),(4,(elt 2761768521905216006))]
theorem bd3:∀v∈U3,v.1<128:=by simp[U3]
theorem b3_000:check U3 [] 3 0 0=true:=by decide +kernel
theorem b3_001:check U3 [low5] 2 0 0=true:=by decide +kernel
theorem b3_002:check U3 [(sq low5)] 3 0 0=true:=by decide +kernel
theorem b3_004:check U3 [(sq (sq low5))] 3 1 0=true:=by decide +kernel
theorem b3_010:check U3 [lower65] 2 0 0=true:=by decide +kernel
theorem b3_020:check U3 [(sq lower65)] 2 0 0=true:=by decide +kernel
theorem b3_100:check U3 [upper65] 2 (elt 4463202342788745110) (elt 10101250697391976185)=true:=by decide +kernel
theorem a3_000 (p:K[X]) (dp:p.natDegree≤3):act U3 (p)=0:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p)=
  (shiftP p*prod ψ []) by
   simp only[prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_001 (p:K[X]) (dp:p.natDegree≤2):act U3 (p*l)=0:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z001:=get_checked b3_001 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l)=
  C (l)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [low5]) by
   simp only[l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_002 (p:K[X]) (dp:p.natDegree≤3):act U3 (p*l2)=0:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z002:=get_checked b3_002 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l2)=
  C (l2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq low5)]) by
   simp only[l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_004 (p:K[X]) (dp:p.natDegree≤3):act U3 (p*l4)=p:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z004:=get_checked b3_004 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l4)=
  C (l4)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq (sq low5))]) by
   simp only[l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_010 (p:K[X]) (dp:p.natDegree≤2):act U3 (p*h)=0:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z010:=get_checked b3_010 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h)=
  C (h)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [lower65]) by
   simp only[h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_020 (p:K[X]) (dp:p.natDegree≤2):act U3 (p*h2)=0:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z020:=get_checked b3_020 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2)=
  C (h2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq lower65)]) by
   simp only[h2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z020,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a3_100 (p:K[X]) (dp:p.natDegree≤2):act U3 (p*H)=ψ (elt 4463202342788745110)*p+ψ (elt 10101250697391976185)*(shiftP p).coeff 2:=by
 have z000:=get_checked b3_000 p (by omega) (by decide)
 have z100:=get_checked b3_100 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H)=
  C (H)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [upper65]) by
   simp only[H,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z100,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65

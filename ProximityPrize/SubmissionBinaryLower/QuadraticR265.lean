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
def U2:Code:=[(66,(elt 13037878728445249202)),(64,(elt 6747918640748601883)),(34,(elt 272359363314300595)),(32,(elt 18327578298061417623)),(18,(elt 5595255718070123339)),(16,(elt 6233657700844672632)),(10,(elt 13990009918847163549)),(8,(elt 12822724741702223816)),(6,(elt 8261372067391285819)),(4,(elt 5307657184243440645))]
theorem bd2:∀v∈U2,v.1<128:=by simp[U2]
theorem b2_000:check U2 [] 3 0 0=true:=by decide +kernel
theorem b2_001:check U2 [low5] 2 0 0=true:=by decide +kernel
theorem b2_002:check U2 [(sq low5)] 3 0 0=true:=by decide +kernel
theorem b2_004:check U2 [(sq (sq low5))] 3 0 0=true:=by decide +kernel
theorem b2_010:check U2 [lower65] 2 0 0=true:=by decide +kernel
theorem b2_020:check U2 [(sq lower65)] 2 1 0=true:=by decide +kernel
theorem b2_100:check U2 [upper65] 2 (elt 3605702610286385462) (elt 8458979077257505616)=true:=by decide +kernel
theorem a2_000 (p:K[X]) (dp:p.natDegree≤3):act U2 (p)=0:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p)=
  (shiftP p*prod ψ []) by
   simp only[prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_001 (p:K[X]) (dp:p.natDegree≤2):act U2 (p*l)=0:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z001:=get_checked b2_001 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l)=
  C (l)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [low5]) by
   simp only[l,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z001,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_002 (p:K[X]) (dp:p.natDegree≤3):act U2 (p*l2)=0:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z002:=get_checked b2_002 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l2)=
  C (l2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq low5)]) by
   simp only[l2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z002,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_004 (p:K[X]) (dp:p.natDegree≤3):act U2 (p*l4)=0:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z004:=get_checked b2_004 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*l4)=
  C (l4)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq (sq low5))]) by
   simp only[l4,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z004,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_010 (p:K[X]) (dp:p.natDegree≤2):act U2 (p*h)=0:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z010:=get_checked b2_010 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h)=
  C (h)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [lower65]) by
   simp only[h,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z010,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_020 (p:K[X]) (dp:p.natDegree≤2):act U2 (p*h2)=p:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z020:=get_checked b2_020 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*h2)=
  C (h2)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [(sq lower65)]) by
   simp only[h2,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z020,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
theorem a2_100 (p:K[X]) (dp:p.natDegree≤2):act U2 (p*H)=ψ (elt 3605702610286385462)*p+ψ (elt 8458979077257505616)*(shiftP p).coeff 2:=by
 have z000:=get_checked b2_000 p (by omega) (by decide)
 have z100:=get_checked b2_100 p (by omega) (by decide)
 unfold act
 rw[show shiftP (p*H)=
  C (H)*(shiftP p*prod ψ [])+
  (shiftP p*prod ψ [upper65]) by
   simp only[H,prod,map_mul,shift_lin]
   ring]
 simp only[get_add,get_c,z000,z100,map_zero,map_one,zero_mul,one_mul,mul_zero,add_zero,zero_add]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65

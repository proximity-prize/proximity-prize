import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def scan (η:BF64 →+* F) (p:F[X]):F:=
 p.coeff 2 * η (elt 15007592781976051835)+
 p.coeff 4 * η (elt 2681102883090597526)+
 p.coeff 8 * η (elt 15579231096560732239)+
 p.coeff 16 * η (elt 12071587467373723359)+
 p.coeff 32 * η (elt 14726127246391036341)+
 p.coeff 64 * η (elt 12907361385698063342)
variable (η:BF64 →+* F)
theorem scan_sum (p q:F[X]): scan η (p+q)=scan η p+scan η q:=by
 simp only[scan,coeff_add];ring
theorem scan_scale (a:F) (p:F[X]):scan η (C a*p)=a*scan η p:=by
 simp only[scan,coeff_C_mul];ring
theorem scan_small {p:F[X]} (dp:p.natDegree≤1):scan η p=0:=by
 unfold scan
 simp only[coeff_eq_zero_of_natDegree_lt (show p.natDegree<2 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<4 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<8 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<16 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<32 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<64 by omega),zero_mul,add_zero]
theorem scan_high (q:F[X]):scan η (q*Polynomial.X^128)=0:=by
 unfold scan
 simp [coeff_mul_X_pow',show ¬128≤2 by decide,show ¬128≤4 by decide,show ¬128≤8 by decide,show ¬128≤16 by decide,show ¬128≤32 by decide,show ¬128≤64 by decide]
theorem scan0:scan η ((linear η top52))=1:=by
 have c1:((linear η top52)).coeff 2=η (elt 8613978429838502255):=by
  exact coeff_linear η top52 1
 have c2:((linear η top52)).coeff 4=η (elt 14261670969345297925):=by
  exact coeff_linear η top52 2
 have c3:((linear η top52)).coeff 8=η (elt 12254737762656960975):=by
  exact coeff_linear η top52 3
 have c4:((linear η top52)).coeff 16=η (elt 10182419844843396460):=by
  exact coeff_linear η top52 4
 have c5:((linear η top52)).coeff 32=η (elt 17961042017278059423):=by
  exact coeff_linear η top52 5
 have c6:((linear η top52)).coeff 64=η (elt 17727181491632236913):=by
  exact coeff_linear η top52 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_one η]
 exact congrArg η (by decide +kernel)
theorem scan1:scan η ((linear η base52))=0:=by
 have c1:((linear η base52)).coeff 2=η (elt 4710471732561905925):=by
  exact coeff_linear η base52 1
 have c2:((linear η base52)).coeff 4=η (elt 10831700162888645672):=by
  exact coeff_linear η base52 2
 have c3:((linear η base52)).coeff 8=η (elt 12520946048692256141):=by
  exact coeff_linear η base52 3
 have c4:((linear η base52)).coeff 16=η (elt 6499741950313146293):=by
  exact coeff_linear η base52 4
 have c5:((linear η base52)).coeff 32=η (elt 3163616784797158899):=by
  exact coeff_linear η base52 5
 have c6:((linear η base52)).coeff 64=η (elt 8108592117424070881):=by
  exact coeff_linear η base52 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan2:scan η ((linear η low5))=0:=by
 have c1:((linear η low5)).coeff 2=η (elt 16495366075478174036):=by
  exact coeff_linear η low5 1
 have c2:((linear η low5)).coeff 4=η (elt 6968005807143142718):=by
  exact coeff_linear η low5 2
 have c3:((linear η low5)).coeff 8=η (elt 6599959795977431681):=by
  exact coeff_linear η low5 3
 have c4:((linear η low5)).coeff 16=η (elt 6318006798845402184):=by
  exact coeff_linear η low5 4
 have c5:((linear η low5)).coeff 32=η (elt 9920348466408400594):=by
  exact coeff_linear η low5 5
 have c6:((linear η low5)).coeff 64=η (elt 12386826283731707369):=by
  exact coeff_linear η low5 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan3:scan η ((linear η base52)^2)=0:=by
 have c1:((linear η base52)^2).coeff 2=η (elt 8556972696170984457):=by
  have h:=power (linear η base52) (2^0) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η base52)^2).coeff 4=η (elt 11821946058436123297):=by
  have h:=power (linear η base52) (2^1) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η base52)^2).coeff 8=η (elt 9987272087023918810):=by
  have h:=power (linear η base52) (2^2) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η base52)^2).coeff 16=η (elt 17238781532404800204):=by
  have h:=power (linear η base52) (2^3) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η base52)^2).coeff 32=η (elt 17990884516848347489):=by
  have h:=power (linear η base52) (2^4) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η base52)^2).coeff 64=η (elt 8837484785089110965):=by
  have h:=power (linear η base52) (2^5) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan4:scan η ((linear η low5)^2)=0:=by
 have c1:((linear η low5)^2).coeff 2=η (elt 9158326827523393227):=by
  have h:=power (linear η low5) (2^0) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η low5)^2).coeff 4=η (elt 6482736654892209697):=by
  have h:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^2).coeff 8=η (elt 15876300802673912100):=by
  have h:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^2).coeff 16=η (elt 13381561737605908189):=by
  have h:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^2).coeff 32=η (elt 16992344487832168176):=by
  have h:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^2).coeff 64=η (elt 9497451841950448962):=by
  have h:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan5:scan η ((linear η low5)^4)=0:=by
 have c1:((linear η low5)^4).coeff 2=η (elt 0):=by
  rw[show elt 0=(0:BF64) by decide +kernel,map_zero]
  by_contra nz
  obtain ⟨k,e,_⟩:=support_pow (linear η low5) 2 2 nz
  norm_num at e;omega
 have c2:((linear η low5)^4).coeff 4=η (elt 13853645106257191410):=by
  have h:=power (linear η low5) (2^0) 2
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^4).coeff 8=η (elt 17908870440224204909):=by
  have h:=power (linear η low5) (2^1) 2
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^4).coeff 16=η (elt 2969542794763813517):=by
  have h:=power (linear η low5) (2^2) 2
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^4).coeff 32=η (elt 11875116620339056907):=by
  have h:=power (linear η low5) (2^3) 2
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^4).coeff 64=η (elt 789391445589156737):=by
  have h:=power (linear η low5) (2^4) 2
  rw[coeff_linear,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65

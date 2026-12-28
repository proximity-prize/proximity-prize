import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
section UnitJRank65
set_option maxHeartbeats 9000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem qtK (η:BF64 →+* F):
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^4).coeff 112=η (elt 0xb34e5d428ff0f998)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^4).coeff 104=η (elt 0xd1127282e646374e)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^4).coeff 88=η (elt 0xff3716f26a71d334)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^4).coeff 100=η (elt 0x5577b354e3431ac6)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^4).coeff 84=η (elt 0x9aaced43a3c017f3):=by
 have aF:((linear η k4b)).coeff 4=η ((YKN k4b 2)):=by
  exact uek η k4b 2
 have aG:((linear η k4b)).coeff 8=η ((YKN k4b 3)):=by
  exact uek η k4b 3
 have av:((linear η k4b)).coeff 16=η ((YKN k4b 4)):=by
  exact uek η k4b 4
 have aw:((linear η k4b)).coeff 32=η ((YKN k4b 5)):=by
  exact uek η k4b 5
 have am:((linear η k4b)).coeff 64=η ((YKN k4b 6)):=by
  exact uek η k4b 6
 have aC:((linear η k4a)^2).coeff 4=η ((YKN k4a 1)^2):=by
  have eq:=power (linear η k4a) (2^1) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aD:((linear η k4a)^2).coeff 8=η ((YKN k4a 2)^2):=by
  have eq:=power (linear η k4a) (2^2) 1
  rw[uek,←map_pow] at eq
  exact eq
 have ap:((linear η k4a)^2).coeff 16=η ((YKN k4a 3)^2):=by
  have eq:=power (linear η k4a) (2^3) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aq:((linear η k4a)^2).coeff 32=η ((YKN k4a 4)^2):=by
  have eq:=power (linear η k4a) (2^4) 1
  rw[uek,←map_pow] at eq
  exact eq
 have al:((linear η k4a)^2).coeff 64=η ((YKN k4a 5)^2):=by
  have eq:=power (linear η k4a) (2^5) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aH:((linear η low5)^4).coeff 4=η ((YKN low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aI:((linear η low5)^4).coeff 8=η ((YKN low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aB:((linear η low5)^4).coeff 16=η ((YKN low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aA:((linear η low5)^4).coeff 32=η ((YKN low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[uek,←map_pow] at eq
  exact eq
 have ao:((linear η low5)^4).coeff 64=η ((YKN low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[uek,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[k4l (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[av,aw,am,ap,aq,al,aB,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4m (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aG,aw,am,aD,aq,al,aI,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4i (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aG,av,am,aD,ap,al,aI,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4n (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aF,aw,am,aC,aq,al,aH,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4k (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aF,av,am,aC,ap,al,aH,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem qtO (η:BF64 →+* F):
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^2).coeff 112=η (elt 0x13b53ddb4f3c90de)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^2).coeff 104=η (elt 0xa69dafb38fba0489)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^2).coeff 88=η (elt 0x1b7e5f857c18f64f)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^2).coeff 100=η (elt 0x6d604ded2ffaa329)/\
 ((linear η k4b)*(linear η k4a)^2*(linear η low5)^2).coeff 84=η (elt 0xf23baf14a4b90f18):=by
 have aF:((linear η k4b)).coeff 4=η ((YKN k4b 2)):=by
  exact uek η k4b 2
 have aG:((linear η k4b)).coeff 8=η ((YKN k4b 3)):=by
  exact uek η k4b 3
 have av:((linear η k4b)).coeff 16=η ((YKN k4b 4)):=by
  exact uek η k4b 4
 have aw:((linear η k4b)).coeff 32=η ((YKN k4b 5)):=by
  exact uek η k4b 5
 have am:((linear η k4b)).coeff 64=η ((YKN k4b 6)):=by
  exact uek η k4b 6
 have aC:((linear η k4a)^2).coeff 4=η ((YKN k4a 1)^2):=by
  have eq:=power (linear η k4a) (2^1) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aD:((linear η k4a)^2).coeff 8=η ((YKN k4a 2)^2):=by
  have eq:=power (linear η k4a) (2^2) 1
  rw[uek,←map_pow] at eq
  exact eq
 have ap:((linear η k4a)^2).coeff 16=η ((YKN k4a 3)^2):=by
  have eq:=power (linear η k4a) (2^3) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aq:((linear η k4a)^2).coeff 32=η ((YKN k4a 4)^2):=by
  have eq:=power (linear η k4a) (2^4) 1
  rw[uek,←map_pow] at eq
  exact eq
 have al:((linear η k4a)^2).coeff 64=η ((YKN k4a 5)^2):=by
  have eq:=power (linear η k4a) (2^5) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aI:((linear η low5)^2).coeff 4=η ((YKN low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aH:((linear η low5)^2).coeff 8=η ((YKN low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aA:((linear η low5)^2).coeff 16=η ((YKN low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aB:((linear η low5)^2).coeff 32=η ((YKN low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,←map_pow] at eq
  exact eq
 have ao:((linear η low5)^2).coeff 64=η ((YKN low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[k4l (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[av,aw,am,ap,aq,al,aA,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4m (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aG,aw,am,aD,aq,al,aH,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4i (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aG,av,am,aD,ap,al,aH,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4n (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aF,aw,am,aC,aq,al,aI,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4k (ueW η k4b) (show Sparse ((linear η k4a)^2) from (ueW η k4a).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aF,av,am,aC,ap,al,aI,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem qu7 (η:BF64 →+* F):
 ((linear η k4b)*(linear η k4a)*(linear η low5)^4).coeff 112=η (elt 0x7271d91e0d3703d)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^4).coeff 104=η (elt 0xcdd434fd1da2447f)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^4).coeff 88=η (elt 0x790f49b0ad49312c)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^4).coeff 100=η (elt 0xbd131ac608dc17eb)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^4).coeff 84=η (elt 0x271ea27446dcb358):=by
 have aF:((linear η k4b)).coeff 4=η ((YKN k4b 2)):=by
  exact uek η k4b 2
 have aG:((linear η k4b)).coeff 8=η ((YKN k4b 3)):=by
  exact uek η k4b 3
 have av:((linear η k4b)).coeff 16=η ((YKN k4b 4)):=by
  exact uek η k4b 4
 have aw:((linear η k4b)).coeff 32=η ((YKN k4b 5)):=by
  exact uek η k4b 5
 have am:((linear η k4b)).coeff 64=η ((YKN k4b 6)):=by
  exact uek η k4b 6
 have aC:((linear η k4a)).coeff 4=η ((YKN k4a 2)):=by
  exact uek η k4a 2
 have aD:((linear η k4a)).coeff 8=η ((YKN k4a 3)):=by
  exact uek η k4a 3
 have ap:((linear η k4a)).coeff 16=η ((YKN k4a 4)):=by
  exact uek η k4a 4
 have aq:((linear η k4a)).coeff 32=η ((YKN k4a 5)):=by
  exact uek η k4a 5
 have al:((linear η k4a)).coeff 64=η ((YKN k4a 6)):=by
  exact uek η k4a 6
 have aH:((linear η low5)^4).coeff 4=η ((YKN low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aI:((linear η low5)^4).coeff 8=η ((YKN low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aB:((linear η low5)^4).coeff 16=η ((YKN low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[uek,←map_pow] at eq
  exact eq
 have aA:((linear η low5)^4).coeff 32=η ((YKN low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[uek,←map_pow] at eq
  exact eq
 have ao:((linear η low5)^4).coeff 64=η ((YKN low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[uek,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[k4l (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[av,aw,am,ap,aq,al,aB,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4m (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aG,aw,am,aD,aq,al,aI,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4i (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aG,av,am,aD,ap,al,aI,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4n (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aF,aw,am,aC,aq,al,aH,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4k (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[aF,av,am,aC,ap,al,aH,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem qu8 (η:BF64 →+* F):
 ((linear η k4b)*(linear η k4a)*(linear η low5)^2).coeff 112=η (elt 0x421c5b3bca1414e2)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^2).coeff 104=η (elt 0xf9bcae71ffa86b68)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^2).coeff 88=η (elt 0x7d2d53133d558965)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^2).coeff 100=η (elt 0xeb6d1256bd538f29)/\
 ((linear η k4b)*(linear η k4a)*(linear η low5)^2).coeff 84=η (elt 0xe3d2e416aaed4aca):=by
 have aF:((linear η k4b)).coeff 4=η ((YKN k4b 2)):=by
  exact uek η k4b 2
 have aG:((linear η k4b)).coeff 8=η ((YKN k4b 3)):=by
  exact uek η k4b 3
 have av:((linear η k4b)).coeff 16=η ((YKN k4b 4)):=by
  exact uek η k4b 4
 have aw:((linear η k4b)).coeff 32=η ((YKN k4b 5)):=by
  exact uek η k4b 5
 have am:((linear η k4b)).coeff 64=η ((YKN k4b 6)):=by
  exact uek η k4b 6
 have aC:((linear η k4a)).coeff 4=η ((YKN k4a 2)):=by
  exact uek η k4a 2
 have aD:((linear η k4a)).coeff 8=η ((YKN k4a 3)):=by
  exact uek η k4a 3
 have ap:((linear η k4a)).coeff 16=η ((YKN k4a 4)):=by
  exact uek η k4a 4
 have aq:((linear η k4a)).coeff 32=η ((YKN k4a 5)):=by
  exact uek η k4a 5
 have al:((linear η k4a)).coeff 64=η ((YKN k4a 6)):=by
  exact uek η k4a 6
 have aI:((linear η low5)^2).coeff 4=η ((YKN low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aH:((linear η low5)^2).coeff 8=η ((YKN low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aA:((linear η low5)^2).coeff 16=η ((YKN low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aB:((linear η low5)^2).coeff 32=η ((YKN low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,←map_pow] at eq
  exact eq
 have ao:((linear η low5)^2).coeff 64=η ((YKN low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[k4l (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[av,aw,am,ap,aq,al,aA,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4m (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aG,aw,am,aD,aq,al,aH,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4i (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aG,av,am,aD,ap,al,aH,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4n (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aF,aw,am,aC,aq,al,aI,aB,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4k (ueW η k4b) (ueW η k4a) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aF,av,am,aC,ap,al,aI,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem quf (η:BF64 →+* F):
 ((linear η k4b)*(linear η low5)*(linear η low5)^2).coeff 112=η (elt 0x92845402cea56d3)/\
 ((linear η k4b)*(linear η low5)*(linear η low5)^2).coeff 104=η (elt 0xaa433faf7114ebbf)/\
 ((linear η k4b)*(linear η low5)*(linear η low5)^2).coeff 88=η (elt 0x68a4fe0afc3a3db8)/\
 ((linear η k4b)*(linear η low5)*(linear η low5)^2).coeff 100=η (elt 0xdf4fa4767d163e18)/\
 ((linear η k4b)*(linear η low5)*(linear η low5)^2).coeff 84=η (elt 0xec5318a2434503ee):=by
 have aC:((linear η k4b)).coeff 4=η ((YKN k4b 2)):=by
  exact uek η k4b 2
 have aD:((linear η k4b)).coeff 8=η ((YKN k4b 3)):=by
  exact uek η k4b 3
 have ap:((linear η k4b)).coeff 16=η ((YKN k4b 4)):=by
  exact uek η k4b 4
 have aq:((linear η k4b)).coeff 32=η ((YKN k4b 5)):=by
  exact uek η k4b 5
 have al:((linear η k4b)).coeff 64=η ((YKN k4b 6)):=by
  exact uek η k4b 6
 have aH:((linear η low5)).coeff 4=η ((YKN low5 2)):=by
  exact uek η low5 2
 have aF:((linear η low5)).coeff 8=η ((YKN low5 3)):=by
  exact uek η low5 3
 have aw:((linear η low5)).coeff 16=η ((YKN low5 4)):=by
  exact uek η low5 4
 have aB:((linear η low5)).coeff 32=η ((YKN low5 5)):=by
  exact uek η low5 5
 have am:((linear η low5)).coeff 64=η ((YKN low5 6)):=by
  exact uek η low5 6
 have aI:((linear η low5)^2).coeff 4=η ((YKN low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aG:((linear η low5)^2).coeff 8=η ((YKN low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,←map_pow] at eq
  exact eq
 have av:((linear η low5)^2).coeff 16=η ((YKN low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,←map_pow] at eq
  exact eq
 have aA:((linear η low5)^2).coeff 32=η ((YKN low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,←map_pow] at eq
  exact eq
 have ao:((linear η low5)^2).coeff 64=η ((YKN low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[k4l (ueW η k4b) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[ap,aq,al,aw,aB,am,av,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4m (ueW η k4b) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aD,aq,al,aF,aB,am,aG,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4i (ueW η k4b) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aD,ap,al,aF,aw,am,aG,av,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4n (ueW η k4b) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aC,aq,al,aH,aB,am,aI,aA,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[k4k (ueW η k4b) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[aC,ap,al,aH,aw,am,aI,av,ao,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem quj (η:BF64 →+* F) (x y z u v:F)
 (h0:x*η (elt 0xb34e5d428ff0f998)+y*η (elt 0x13b53ddb4f3c90de)+z*η (elt 0x7271d91e0d3703d)+u*η (elt 0x421c5b3bca1414e2)+v*η (elt 0x92845402cea56d3)=0)
 (h1:x*η (elt 0xd1127282e646374e)+y*η (elt 0xa69dafb38fba0489)+z*η (elt 0xcdd434fd1da2447f)+u*η (elt 0xf9bcae71ffa86b68)+v*η (elt 0xaa433faf7114ebbf)=0)
 (h2:x*η (elt 0xff3716f26a71d334)+y*η (elt 0x1b7e5f857c18f64f)+z*η (elt 0x790f49b0ad49312c)+u*η (elt 0x7d2d53133d558965)+v*η (elt 0x68a4fe0afc3a3db8)=0)
 (h3:x*η (elt 0x5577b354e3431ac6)+y*η (elt 0x6d604ded2ffaa329)+z*η (elt 0xbd131ac608dc17eb)+u*η (elt 0xeb6d1256bd538f29)+v*η (elt 0xdf4fa4767d163e18)=0)
 (h4:x*η (elt 0x9aaced43a3c017f3)+y*η (elt 0xf23baf14a4b90f18)+z*η (elt 0x271ea27446dcb358)+u*η (elt 0xe3d2e416aaed4aca)+v*η (elt 0xec5318a2434503ee)=0)
 :x=0/\y=0/\z=0/\u=0/\v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have e0:elt 0x1594588cf0f23a47*elt 0xb34e5d428ff0f998+elt 0x7563ea1f2061ad50*elt 0xd1127282e646374e+elt 0x519ef014f5b12dc8*elt 0xff3716f26a71d334+elt 0xf3da3095fd99a1a1*elt 0x5577b354e3431ac6+elt 0x60649bf9331aed79*elt 0x9aaced43a3c017f3=1:=by decide +kernel
  have e1:elt 0x1594588cf0f23a47*elt 0x13b53ddb4f3c90de+elt 0x7563ea1f2061ad50*elt 0xa69dafb38fba0489+elt 0x519ef014f5b12dc8*elt 0x1b7e5f857c18f64f+elt 0xf3da3095fd99a1a1*elt 0x6d604ded2ffaa329+elt 0x60649bf9331aed79*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have e2:elt 0x1594588cf0f23a47*elt 0x7271d91e0d3703d+elt 0x7563ea1f2061ad50*elt 0xcdd434fd1da2447f+elt 0x519ef014f5b12dc8*elt 0x790f49b0ad49312c+elt 0xf3da3095fd99a1a1*elt 0xbd131ac608dc17eb+elt 0x60649bf9331aed79*elt 0x271ea27446dcb358=0:=by decide +kernel
  have e3:elt 0x1594588cf0f23a47*elt 0x421c5b3bca1414e2+elt 0x7563ea1f2061ad50*elt 0xf9bcae71ffa86b68+elt 0x519ef014f5b12dc8*elt 0x7d2d53133d558965+elt 0xf3da3095fd99a1a1*elt 0xeb6d1256bd538f29+elt 0x60649bf9331aed79*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e4:elt 0x1594588cf0f23a47*elt 0x92845402cea56d3+elt 0x7563ea1f2061ad50*elt 0xaa433faf7114ebbf+elt 0x519ef014f5b12dc8*elt 0x68a4fe0afc3a3db8+elt 0xf3da3095fd99a1a1*elt 0xdf4fa4767d163e18+elt 0x60649bf9331aed79*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x1594588cf0f23a47)*η (elt 0xb34e5d428ff0f998)+η (elt 0x7563ea1f2061ad50)*η (elt 0xd1127282e646374e)+η (elt 0x519ef014f5b12dc8)*η (elt 0xff3716f26a71d334)+η (elt 0xf3da3095fd99a1a1)*η (elt 0x5577b354e3431ac6)+η (elt 0x60649bf9331aed79)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x1594588cf0f23a47)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x7563ea1f2061ad50)*η (elt 0xa69dafb38fba0489)+η (elt 0x519ef014f5b12dc8)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xf3da3095fd99a1a1)*η (elt 0x6d604ded2ffaa329)+η (elt 0x60649bf9331aed79)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x1594588cf0f23a47)*η (elt 0x7271d91e0d3703d)+η (elt 0x7563ea1f2061ad50)*η (elt 0xcdd434fd1da2447f)+η (elt 0x519ef014f5b12dc8)*η (elt 0x790f49b0ad49312c)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xbd131ac608dc17eb)+η (elt 0x60649bf9331aed79)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x1594588cf0f23a47)*η (elt 0x421c5b3bca1414e2)+η (elt 0x7563ea1f2061ad50)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x519ef014f5b12dc8)*η (elt 0x7d2d53133d558965)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xeb6d1256bd538f29)+η (elt 0x60649bf9331aed79)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x1594588cf0f23a47)*η (elt 0x92845402cea56d3)+η (elt 0x7563ea1f2061ad50)*η (elt 0xaa433faf7114ebbf)+η (elt 0x519ef014f5b12dc8)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xdf4fa4767d163e18)+η (elt 0x60649bf9331aed79)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x1594588cf0f23a47)*h0 + η (elt 0x7563ea1f2061ad50)*h1 + η (elt 0x519ef014f5b12dc8)*h2 + η (elt 0xf3da3095fd99a1a1)*h3 + η (elt 0x60649bf9331aed79)*h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 0x2f05a4e7dfca3371*elt 0xb34e5d428ff0f998+elt 0xecbf6f0f1553085f*elt 0xd1127282e646374e+elt 0xf13201d257ede874*elt 0xff3716f26a71d334+elt 0xd2d5628df6c675c*elt 0x5577b354e3431ac6+elt 0xebbdda38ba319af4*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have e1:elt 0x2f05a4e7dfca3371*elt 0x13b53ddb4f3c90de+elt 0xecbf6f0f1553085f*elt 0xa69dafb38fba0489+elt 0xf13201d257ede874*elt 0x1b7e5f857c18f64f+elt 0xd2d5628df6c675c*elt 0x6d604ded2ffaa329+elt 0xebbdda38ba319af4*elt 0xf23baf14a4b90f18=1:=by decide +kernel
  have e2:elt 0x2f05a4e7dfca3371*elt 0x7271d91e0d3703d+elt 0xecbf6f0f1553085f*elt 0xcdd434fd1da2447f+elt 0xf13201d257ede874*elt 0x790f49b0ad49312c+elt 0xd2d5628df6c675c*elt 0xbd131ac608dc17eb+elt 0xebbdda38ba319af4*elt 0x271ea27446dcb358=0:=by decide +kernel
  have e3:elt 0x2f05a4e7dfca3371*elt 0x421c5b3bca1414e2+elt 0xecbf6f0f1553085f*elt 0xf9bcae71ffa86b68+elt 0xf13201d257ede874*elt 0x7d2d53133d558965+elt 0xd2d5628df6c675c*elt 0xeb6d1256bd538f29+elt 0xebbdda38ba319af4*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e4:elt 0x2f05a4e7dfca3371*elt 0x92845402cea56d3+elt 0xecbf6f0f1553085f*elt 0xaa433faf7114ebbf+elt 0xf13201d257ede874*elt 0x68a4fe0afc3a3db8+elt 0xd2d5628df6c675c*elt 0xdf4fa4767d163e18+elt 0xebbdda38ba319af4*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x2f05a4e7dfca3371)*η (elt 0xb34e5d428ff0f998)+η (elt 0xecbf6f0f1553085f)*η (elt 0xd1127282e646374e)+η (elt 0xf13201d257ede874)*η (elt 0xff3716f26a71d334)+η (elt 0xd2d5628df6c675c)*η (elt 0x5577b354e3431ac6)+η (elt 0xebbdda38ba319af4)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x13b53ddb4f3c90de)+η (elt 0xecbf6f0f1553085f)*η (elt 0xa69dafb38fba0489)+η (elt 0xf13201d257ede874)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xd2d5628df6c675c)*η (elt 0x6d604ded2ffaa329)+η (elt 0xebbdda38ba319af4)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x7271d91e0d3703d)+η (elt 0xecbf6f0f1553085f)*η (elt 0xcdd434fd1da2447f)+η (elt 0xf13201d257ede874)*η (elt 0x790f49b0ad49312c)+η (elt 0xd2d5628df6c675c)*η (elt 0xbd131ac608dc17eb)+η (elt 0xebbdda38ba319af4)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x421c5b3bca1414e2)+η (elt 0xecbf6f0f1553085f)*η (elt 0xf9bcae71ffa86b68)+η (elt 0xf13201d257ede874)*η (elt 0x7d2d53133d558965)+η (elt 0xd2d5628df6c675c)*η (elt 0xeb6d1256bd538f29)+η (elt 0xebbdda38ba319af4)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x92845402cea56d3)+η (elt 0xecbf6f0f1553085f)*η (elt 0xaa433faf7114ebbf)+η (elt 0xf13201d257ede874)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xd2d5628df6c675c)*η (elt 0xdf4fa4767d163e18)+η (elt 0xebbdda38ba319af4)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x2f05a4e7dfca3371)*h0 + η (elt 0xecbf6f0f1553085f)*h1 + η (elt 0xf13201d257ede874)*h2 + η (elt 0xd2d5628df6c675c)*h3 + η (elt 0xebbdda38ba319af4)*h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 0x19ab01a85ca69f9a*elt 0xb34e5d428ff0f998+elt 0x4ff4355c55e21f9a*elt 0xd1127282e646374e+elt 0x7ffa5afdbab572ef*elt 0xff3716f26a71d334+elt 0xf8b47d069758601d*elt 0x5577b354e3431ac6+elt 0x2deeba7637e2e7e2*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have e1:elt 0x19ab01a85ca69f9a*elt 0x13b53ddb4f3c90de+elt 0x4ff4355c55e21f9a*elt 0xa69dafb38fba0489+elt 0x7ffa5afdbab572ef*elt 0x1b7e5f857c18f64f+elt 0xf8b47d069758601d*elt 0x6d604ded2ffaa329+elt 0x2deeba7637e2e7e2*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have e2:elt 0x19ab01a85ca69f9a*elt 0x7271d91e0d3703d+elt 0x4ff4355c55e21f9a*elt 0xcdd434fd1da2447f+elt 0x7ffa5afdbab572ef*elt 0x790f49b0ad49312c+elt 0xf8b47d069758601d*elt 0xbd131ac608dc17eb+elt 0x2deeba7637e2e7e2*elt 0x271ea27446dcb358=1:=by decide +kernel
  have e3:elt 0x19ab01a85ca69f9a*elt 0x421c5b3bca1414e2+elt 0x4ff4355c55e21f9a*elt 0xf9bcae71ffa86b68+elt 0x7ffa5afdbab572ef*elt 0x7d2d53133d558965+elt 0xf8b47d069758601d*elt 0xeb6d1256bd538f29+elt 0x2deeba7637e2e7e2*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e4:elt 0x19ab01a85ca69f9a*elt 0x92845402cea56d3+elt 0x4ff4355c55e21f9a*elt 0xaa433faf7114ebbf+elt 0x7ffa5afdbab572ef*elt 0x68a4fe0afc3a3db8+elt 0xf8b47d069758601d*elt 0xdf4fa4767d163e18+elt 0x2deeba7637e2e7e2*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x19ab01a85ca69f9a)*η (elt 0xb34e5d428ff0f998)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xd1127282e646374e)+η (elt 0x7ffa5afdbab572ef)*η (elt 0xff3716f26a71d334)+η (elt 0xf8b47d069758601d)*η (elt 0x5577b354e3431ac6)+η (elt 0x2deeba7637e2e7e2)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xa69dafb38fba0489)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xf8b47d069758601d)*η (elt 0x6d604ded2ffaa329)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x7271d91e0d3703d)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xcdd434fd1da2447f)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x790f49b0ad49312c)+η (elt 0xf8b47d069758601d)*η (elt 0xbd131ac608dc17eb)+η (elt 0x2deeba7637e2e7e2)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x421c5b3bca1414e2)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x7d2d53133d558965)+η (elt 0xf8b47d069758601d)*η (elt 0xeb6d1256bd538f29)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x92845402cea56d3)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xaa433faf7114ebbf)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xf8b47d069758601d)*η (elt 0xdf4fa4767d163e18)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x19ab01a85ca69f9a)*h0 + η (elt 0x4ff4355c55e21f9a)*h1 + η (elt 0x7ffa5afdbab572ef)*h2 + η (elt 0xf8b47d069758601d)*h3 + η (elt 0x2deeba7637e2e7e2)*h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 0x402fb0a0399bdf9b*elt 0xb34e5d428ff0f998+elt 0x558bb74c8bcce738*elt 0xd1127282e646374e+elt 0x992902f60045878d*elt 0xff3716f26a71d334+elt 0x6e562f002de5d07d*elt 0x5577b354e3431ac6+elt 0xed1a23bdf1cf956f*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have e1:elt 0x402fb0a0399bdf9b*elt 0x13b53ddb4f3c90de+elt 0x558bb74c8bcce738*elt 0xa69dafb38fba0489+elt 0x992902f60045878d*elt 0x1b7e5f857c18f64f+elt 0x6e562f002de5d07d*elt 0x6d604ded2ffaa329+elt 0xed1a23bdf1cf956f*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have e2:elt 0x402fb0a0399bdf9b*elt 0x7271d91e0d3703d+elt 0x558bb74c8bcce738*elt 0xcdd434fd1da2447f+elt 0x992902f60045878d*elt 0x790f49b0ad49312c+elt 0x6e562f002de5d07d*elt 0xbd131ac608dc17eb+elt 0xed1a23bdf1cf956f*elt 0x271ea27446dcb358=0:=by decide +kernel
  have e3:elt 0x402fb0a0399bdf9b*elt 0x421c5b3bca1414e2+elt 0x558bb74c8bcce738*elt 0xf9bcae71ffa86b68+elt 0x992902f60045878d*elt 0x7d2d53133d558965+elt 0x6e562f002de5d07d*elt 0xeb6d1256bd538f29+elt 0xed1a23bdf1cf956f*elt 0xe3d2e416aaed4aca=1:=by decide +kernel
  have e4:elt 0x402fb0a0399bdf9b*elt 0x92845402cea56d3+elt 0x558bb74c8bcce738*elt 0xaa433faf7114ebbf+elt 0x992902f60045878d*elt 0x68a4fe0afc3a3db8+elt 0x6e562f002de5d07d*elt 0xdf4fa4767d163e18+elt 0xed1a23bdf1cf956f*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x402fb0a0399bdf9b)*η (elt 0xb34e5d428ff0f998)+η (elt 0x558bb74c8bcce738)*η (elt 0xd1127282e646374e)+η (elt 0x992902f60045878d)*η (elt 0xff3716f26a71d334)+η (elt 0x6e562f002de5d07d)*η (elt 0x5577b354e3431ac6)+η (elt 0xed1a23bdf1cf956f)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x558bb74c8bcce738)*η (elt 0xa69dafb38fba0489)+η (elt 0x992902f60045878d)*η (elt 0x1b7e5f857c18f64f)+η (elt 0x6e562f002de5d07d)*η (elt 0x6d604ded2ffaa329)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x7271d91e0d3703d)+η (elt 0x558bb74c8bcce738)*η (elt 0xcdd434fd1da2447f)+η (elt 0x992902f60045878d)*η (elt 0x790f49b0ad49312c)+η (elt 0x6e562f002de5d07d)*η (elt 0xbd131ac608dc17eb)+η (elt 0xed1a23bdf1cf956f)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x421c5b3bca1414e2)+η (elt 0x558bb74c8bcce738)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x992902f60045878d)*η (elt 0x7d2d53133d558965)+η (elt 0x6e562f002de5d07d)*η (elt 0xeb6d1256bd538f29)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x92845402cea56d3)+η (elt 0x558bb74c8bcce738)*η (elt 0xaa433faf7114ebbf)+η (elt 0x992902f60045878d)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0x6e562f002de5d07d)*η (elt 0xdf4fa4767d163e18)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x402fb0a0399bdf9b)*h0 + η (elt 0x558bb74c8bcce738)*h1 + η (elt 0x992902f60045878d)*h2 + η (elt 0x6e562f002de5d07d)*h3 + η (elt 0xed1a23bdf1cf956f)*h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 0xe2467fdeb68bdd15*elt 0xb34e5d428ff0f998+elt 0x73d9725be84250fc*elt 0xd1127282e646374e+elt 0x48f7007d21da8087*elt 0xff3716f26a71d334+elt 0xe1a4d513af01c20b*elt 0x5577b354e3431ac6+elt 0x3c66ef22323f63d4*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have e1:elt 0xe2467fdeb68bdd15*elt 0x13b53ddb4f3c90de+elt 0x73d9725be84250fc*elt 0xa69dafb38fba0489+elt 0x48f7007d21da8087*elt 0x1b7e5f857c18f64f+elt 0xe1a4d513af01c20b*elt 0x6d604ded2ffaa329+elt 0x3c66ef22323f63d4*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have e2:elt 0xe2467fdeb68bdd15*elt 0x7271d91e0d3703d+elt 0x73d9725be84250fc*elt 0xcdd434fd1da2447f+elt 0x48f7007d21da8087*elt 0x790f49b0ad49312c+elt 0xe1a4d513af01c20b*elt 0xbd131ac608dc17eb+elt 0x3c66ef22323f63d4*elt 0x271ea27446dcb358=0:=by decide +kernel
  have e3:elt 0xe2467fdeb68bdd15*elt 0x421c5b3bca1414e2+elt 0x73d9725be84250fc*elt 0xf9bcae71ffa86b68+elt 0x48f7007d21da8087*elt 0x7d2d53133d558965+elt 0xe1a4d513af01c20b*elt 0xeb6d1256bd538f29+elt 0x3c66ef22323f63d4*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e4:elt 0xe2467fdeb68bdd15*elt 0x92845402cea56d3+elt 0x73d9725be84250fc*elt 0xaa433faf7114ebbf+elt 0x48f7007d21da8087*elt 0x68a4fe0afc3a3db8+elt 0xe1a4d513af01c20b*elt 0xdf4fa4767d163e18+elt 0x3c66ef22323f63d4*elt 0xec5318a2434503ee=1:=by decide +kernel
  have g:x*(η (elt 0xe2467fdeb68bdd15)*η (elt 0xb34e5d428ff0f998)+η (elt 0x73d9725be84250fc)*η (elt 0xd1127282e646374e)+η (elt 0x48f7007d21da8087)*η (elt 0xff3716f26a71d334)+η (elt 0xe1a4d513af01c20b)*η (elt 0x5577b354e3431ac6)+η (elt 0x3c66ef22323f63d4)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x73d9725be84250fc)*η (elt 0xa69dafb38fba0489)+η (elt 0x48f7007d21da8087)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xe1a4d513af01c20b)*η (elt 0x6d604ded2ffaa329)+η (elt 0x3c66ef22323f63d4)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x7271d91e0d3703d)+η (elt 0x73d9725be84250fc)*η (elt 0xcdd434fd1da2447f)+η (elt 0x48f7007d21da8087)*η (elt 0x790f49b0ad49312c)+η (elt 0xe1a4d513af01c20b)*η (elt 0xbd131ac608dc17eb)+η (elt 0x3c66ef22323f63d4)*η (elt 0x271ea27446dcb358))+u*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x421c5b3bca1414e2)+η (elt 0x73d9725be84250fc)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x48f7007d21da8087)*η (elt 0x7d2d53133d558965)+η (elt 0xe1a4d513af01c20b)*η (elt 0xeb6d1256bd538f29)+η (elt 0x3c66ef22323f63d4)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x92845402cea56d3)+η (elt 0x73d9725be84250fc)*η (elt 0xaa433faf7114ebbf)+η (elt 0x48f7007d21da8087)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xe1a4d513af01c20b)*η (elt 0xdf4fa4767d163e18)+η (elt 0x3c66ef22323f63d4)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0xe2467fdeb68bdd15)*h0 + η (elt 0x73d9725be84250fc)*h1 + η (elt 0x48f7007d21da8087)*h2 + η (elt 0xe1a4d513af01c20b)*h3 + η (elt 0x3c66ef22323f63d4)*h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJRank65
section UnitJExpand65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private def a7 (x:ℕ):Prop:=x<=4\/x=8\/x=16\/x=32\/x=64
private theorem a8 {p:F[X]} (hp:Sparse p) {n:ℕ} (h:p.coeff n≠0):
  ∃i j:ℕ,a7 i/\(j=0\/i=0)/\n=128*j+i:=by
 by_cases nx:n<128
 ·exact ⟨n,0,by have:=bits hp h nx;unfold a7;omega,Or.inl rfl,by omega⟩
 obtain ⟨i,rfl⟩:=hp n (by omega) h
 have a:7<=i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt nx)
 obtain ⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a
 exact ⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
theorem zIg {a b:F[X]} {n:ℕ} (h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i<=a.natDegree/\n=128*j+i:=by
 obtain ⟨i,k,e,hi,hk⟩:=factor h
 obtain ⟨j,hj,_⟩:=uiL b 7 k hk
 norm_num at hj
 exact ⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private theorem ai {p:F[X]} (hp:Sparse p) {k:ℕ} (nz:(p).coeff k≠0):
  ∃p j:ℕ,a7 p/\(j=0\/p=0)/\k=128*j+p:=by
 exact a8 hp nz
private theorem a9 {p q:F[X]} (hp:Sparse p) (hq:Sparse q) {k:ℕ} (nz:(p*q).coeff k≠0):
  ∃p q j:ℕ,a7 p/\a7 q/\(j=0\/p=0\/q=0)/\k=128*j+p+q:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,j,p₁,z₁,ej⟩:=ai hp hx
 obtain ⟨q₀,d,q₁,z₂,ed⟩:=a8 hq hy
 exact ⟨p₀,q₀,j+d,p₁,q₁,by omega,by omega⟩
private theorem aj {p q r:F[X]} (hp:Sparse p) (hq:Sparse q) (hr:Sparse r) {k:ℕ} (nz:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,a7 p/\a7 q/\a7 r/\(j=0\/p=0\/q=0\/r=0)/\k=128*j+p+q+r:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,q₀,j,p₁,q₁,z₁,ej⟩:=a9 hp hq hx
 obtain ⟨r₀,d,r₁,z₂,ed⟩:=a8 hr hy
 exact ⟨p₀,q₀,r₀,j+d,p₁,q₁,r₁,by omega,by omega⟩
def zIe (i:ℕ):Prop:=i=112\/i=104\/i=88\/i=100\/i=84
theorem zIb {a p q:F[X]} (ha:a.natDegree<=3) (hp:Sparse p) (hq:Sparse q)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:zIe i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=zIg hx
 obtain ⟨v,w,d,hv,hw,_,ey⟩:=a9 hp hq hy
 unfold a7 at hv hw
 unfold zIe at di
 have hit:j+d=m:=by omega
 omega
theorem zIZ {a p:F[X]} (ha:a.natDegree<=4) (hp:Sparse p)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:zIe i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=zIg hx
 obtain ⟨v,d,hv,_,ey⟩:=a8 hp hy
 unfold a7 at hv
 unfold zIe at di
 omega
private theorem arithmetic (x y z d u j n m i:ℕ)
 (hx:a7 x) (hy:a7 y) (hz:a7 z) (rest:d=0\/x=0\/y=0\/z=0)
 (di:zIe i) (hu:u<=3) (cn:n<=3) (le:128*j+u<=n+128*m)
 (eq:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m/\128*d+x+y+z=i:=by
 unfold a7 at hx hy hz
 unfold zIe at di
 have x1:x<=64:=by clear * - hx;omega
 have y1:y<=64:=by clear * - hy;omega
 have z1:z<=64:=by clear * - hz;omega
 have hit:j+d=m:=by omega
 have top:x+y+z=i:=by
  rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 have hd:d=0:=by
  rcases rest with h|h|h|h
  ·exact h
  all_goals rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
theorem qtz {a p q r:F[X]} (ha:a.natDegree<=3) (hp:Sparse p) (hq:Sparse q) (hr:Sparse r)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:zIe i)
  (le:(a*b^128).natDegree<=n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 ·rintro ⟨x,y⟩ mem outside
  have eq:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra nz
  have hx:(a*b^128).coeff x≠0:=left_ne_zero_of_mul nz
  obtain ⟨u,j,hu,ex⟩:=zIg hx
  obtain ⟨x0,y0,z0,d,vx,vy,vz,rest,ey⟩:=aj hp hq hr (right_ne_zero_of_mul nz:(p*q*r).coeff y≠0)
  have al: x<=n+128*m:=(le_natDegree_of_ne_zero hx).trans le
  apply outside
  rw[Prod.mk.injEq,ex,ey]
  exact arithmetic _ _ _ _ _ _ _ _ _ vx vy vz rest di (hu.trans ha) cn (ex ▸ al) (by rw[←ex,←ey];exact eq)
 ·intro h;exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def obstruction (a b c d f g h y l:F[X]):Prop:=
 (a*h+d)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))^2+(b*h+f)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))*(a^128*l^2+b^128*l+c^128)+(c*h+g)*(a^128*l^2+b^128*l+c^128)^2=0
variable {a b c d f g h y l:F[X]}
theorem quw (eq:obstruction a b c d f g h y l):
  (a*(a^2)^128)*(h*y^2*l^4)+
  (a*(b^2)^128)*(h*y^2*l^2)+
  (b*(a^2)^128)*(h*y*l^4)+
  (b*(b^2)^128)*(h*y*l^2)+
  (b*(a*f+b*d)^128)*(h*l*l^2)+
  (a*(c^2)^128)*(h*y^2)+
  (d*(a^2)^128)*(y^2*l^4)+
  (d*(b^2)^128)*(y^2*l^2)+
  (d*(c^2)^128)*(y^2*1)+
  (b*(c^2)^128)*(h*y)+
  (f*(a^2)^128)*(y*l^4)+
  (f*(b^2)^128)*(y*l^2)+
  (f*(c^2)^128)*(y*1)+
  (c*(a^2)^128)*(h*l^4)+
  (c*(b^2)^128)*(h*l^2)+
  (c*(c^2)^128)*(h*1)+
  (g*(a^2)^128)*(l^4)+
  (g*(b^2)^128)*(l^2)+
  (g*(c^2)^128)*(1)+
  (a*(d^2)^128)*(h*l^4)+
  (a*(f^2)^128)*(h*l^2)+
  (a*(g^2)^128)*(h*1)+
  (d*(d^2)^128)*(l^4*1)+
  (d*(f^2)^128)*(l^2*1)+
  (d*(g^2)^128)*(1*1)+
  (b*(a*d)^128)*(h*l^4)+
  (b*(a*g)^128)*(h*l^2)+
  (b*(b*f)^128)*(h*l^2)+
  (b*(b*g)^128)*(h*l)+
  (b*(c*d)^128)*(h*l^2)+
  (b*(c*f)^128)*(h*l)+
  (b*(c*g)^128)*(h*1)+
  (f*(a*d)^128)*(l^4*1)+
  (f*(a*g)^128)*(l^2*1)+
  (f*(b*f)^128)*(l^2*1)+
  (f*(b*g)^128)*(l*1)+
  (f*(c*d)^128)*(l^2*1)+
  (f*(c*f)^128)*(l*1)+
  (f*(c*g)^128)*(1*1)+
  (f*(a*f+b*d)^128)*(l*l^2)=0:=by
 unfold obstruction at eq
 rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at eq
 have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7
 rw[z]
 linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) eq
theorem qtI
 (ha:a.natDegree<=3)
 (hb:b.natDegree<=3)
 (hc:c.natDegree<=3)
 (hd:d.natDegree<=3)
 (hf:f.natDegree<=3)
 (hg:g.natDegree<=4) (sh:Sparse h) (sy:Sparse y) (sl:Sparse l)
 (eq:obstruction a b c d f g h y l)
 (m n i:ℕ) (cn:n<=3) (di:zIe i)
 (l0:(a*(a^2)^128).natDegree<=n+128*m)
 (l1:(a*(b^2)^128).natDegree<=n+128*m)
 (l2:(b*(a^2)^128).natDegree<=n+128*m)
 (l3:(b*(b^2)^128).natDegree<=n+128*m)
 (l4:(b*(a*f+b*d)^128).natDegree<=n+128*m)
 : (a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
   (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
   (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
   (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
   (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have one:Sparse (1:F[X]):=u1C (by simp)
 have yy:Sparse (y^2):=sy.twist 1
 have ll:Sparse (l^2):=sl.twist 1
 have al:Sparse (l^4):=sl.twist 2
 have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (quw eq)
 simp only[coeff_add,
  coeff_zero,
  qtz ha sh yy al (a^2) m n i cn di l0,
  qtz ha sh yy ll (b^2) m n i cn di l1,
  qtz hb sh sy al (a^2) m n i cn di l2,
  qtz hb sh sy ll (b^2) m n i cn di l3,
  qtz hb sh sl ll (a*f+b*d) m n i cn di l4,
  zIb ha sh yy (c^2) m n i cn di,
  zIb hd yy al (a^2) m n i cn di,
  zIb hd yy ll (b^2) m n i cn di,
  zIb hd yy one (c^2) m n i cn di,
  zIb hb sh sy (c^2) m n i cn di,
  zIb hf sy al (a^2) m n i cn di,
  zIb hf sy ll (b^2) m n i cn di,
  zIb hf sy one (c^2) m n i cn di,
  zIb hc sh al (a^2) m n i cn di,
  zIb hc sh ll (b^2) m n i cn di,
  zIb hc sh one (c^2) m n i cn di,
  zIZ hg al (a^2) m n i cn di,
  zIZ hg ll (b^2) m n i cn di,
  zIZ hg one (c^2) m n i cn di,
  zIb ha sh al (d^2) m n i cn di,
  zIb ha sh ll (f^2) m n i cn di,
  zIb ha sh one (g^2) m n i cn di,
  zIb hd al one (d^2) m n i cn di,
  zIb hd ll one (f^2) m n i cn di,
  zIb hd one one (g^2) m n i cn di,
  zIb hb sh al (a*d) m n i cn di,
  zIb hb sh ll (a*g) m n i cn di,
  zIb hb sh ll (b*f) m n i cn di,
  zIb hb sh sl (b*g) m n i cn di,
  zIb hb sh ll (c*d) m n i cn di,
  zIb hb sh sl (c*f) m n i cn di,
  zIb hb sh one (c*g) m n i cn di,
  zIb hf al one (a*d) m n i cn di,
  zIb hf ll one (a*g) m n i cn di,
  zIb hf ll one (b*f) m n i cn di,
  zIb hf sl one (b*g) m n i cn di,
  zIb hf ll one (c*d) m n i cn di,
  zIb hf sl one (c*f) m n i cn di,
  zIb hf one one (c*g) m n i cn di,
  zIb hf sl ll (a*f+b*d) m n i cn di,add_zero] at g0
 exact g0
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJExpand65
section UnitJQuart65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem shape {a:F[X]} (ha:a.natDegree<=3) (b:F[X]):
    ∃ m n:ℕ,n<=3/\(a*b^128).natDegree=n+128*m:=by
 by_cases hz:a*b^128=0
 ·exact ⟨0,0,by decide,by simp [hz]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp hz
 exact ⟨b.natDegree,a.natDegree,ha,by rw[natDegree_mul ax bx,natDegree_pow]⟩
theorem kdz (η:BF64 →+* F) {a b c d f g:F[X]}
 (ha:a.natDegree<=3) (hb:b.natDegree<=3) (hc:c.natDegree<=3)
 (hd:d.natDegree<=3) (hf:f.natDegree<=3) (hg:g.natDegree<=4) (nz:a≠0\/b≠0)
 (eq:obstruction a b c d f g (linear η k4b) (linear η k4a) (linear η low5)): False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne
 obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have cap:∀ p∈S,p.natDegree<=w.natDegree:=by
  intro p h
  by_cases z:p=0
  ·simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only [S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n<=3/\w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  ·exact shape ha _
  ·exact shape ha _
  ·exact shape hb _
  ·exact shape hb _
  ·exact shape hb _
 rw[en] at cap
 have row:=fun i (hi:zIe i) => qtI ha hb hc hd hf hg (ueW η k4b)
  (ueW η k4a) (ueW η low5) eq m n i cn hi
  (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S]))
 obtain ⟨ap,al,ao,aq,am⟩:=qtK η
 obtain ⟨p10,p11,p12,p13,p14⟩:=qtO η
 obtain ⟨p20,p21,p22,p23,p24⟩:=qu7 η
 obtain ⟨p30,p31,p32,p33,p34⟩:=qu8 η
 obtain ⟨p40,p41,p42,p43,p44⟩:=quf η
 have q0:=row 112 (by unfold zIe;decide)
 rw[ap,p10,p20,p30,p40] at q0
 have q1:=row 104 (by unfold zIe;decide)
 rw[al,p11,p21,p31,p41] at q1
 have q2:=row 88 (by unfold zIe;decide)
 rw[ao,p12,p22,p32,p42] at q2
 have q3:=row 100 (by unfold zIe;decide)
 rw[aq,p13,p23,p33,p43] at q3
 have q4:=row 84 (by unfold zIe;decide)
 rw[am,p14,p24,p34,p44] at q4
 obtain ⟨z0,z1,z2,z3,z4⟩:=quj η _ _ _ _ _ q0 q1 q2 q3 q4
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
 ·exact z0
 ·exact z1
 ·exact z2
 ·exact z3
 ·exact z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def kdw (a b c x y:F[X]):F[X]:=a*x^2+b*x*y+c*y^2
private theorem ab {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree) (da:a.natDegree<=1200) (k:ℕ) (e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem ak {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree)
 (da:a.natDegree<=1200) (db:b.natDegree<=1200) (dc:c.natDegree<=1200)
 (dd:d.natDegree<=1200) (df:f.natDegree<=1200)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=ab (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=ab (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=ab (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=ab (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
theorem kdP {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:1200<max x.natDegree y.natDegree)
 (dA:A.natDegree<=600)
 (dB:B.natDegree<=600)
 (dC₀:C₀.natDegree<=600)
 (dD:D.natDegree<=600)
 (dE:E.natDegree<=600)
 (dG:G.natDegree<=600)
 (da:a.natDegree<=600)
 (db:b.natDegree<=600)
 (dc:c.natDegree<=600)
 (dd:d.natDegree<=600)
 (df:f.natDegree<=600)
 (dg:g.natDegree<=600)
 (eq:kdw A B C₀ x y*kdw d f g x y=kdw D E G x y*kdw a b c x y) (l:F[X]):
 kdw A B C₀ l 1*kdw d f g l 1=kdw D E G l 1*kdw a b c l 1:=by
 unfold kdw at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree<=1200:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree<=1200:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree<=1200:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree<=1200:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree<=1200:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain ⟨z4,z3,z2,z1,z0⟩:=ak cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply ak cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJQuart65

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
lemma tile0 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 112=η (elt 0xb34e5d428ff0f998) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 104=η (elt 0xd1127282e646374e) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 88=η (elt 0xff3716f26a71d334) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 100=η (elt 0x5577b354e3431ac6) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 84=η (elt 0x9aaced43a3c017f3):=by
 have m : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have n : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have g : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have c : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have k : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have a:=power (linear η base52) (2^1) 1;rw[uek,<-map_pow] at a;exact a
 have l : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have a:=power (linear η base52) (2^2) 1;rw[uek,<-map_pow] at a;exact a
 have e : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have a:=power (linear η base52) (2^3) 1;rw[uek,<-map_pow] at a;exact a
 have f : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have a:=power (linear η base52) (2^4) 1;rw[uek,<-map_pow] at a;exact a
 have b : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have a:=power (linear η base52) (2^5) 1;rw[uek,<-map_pow] at a;exact a
 have o : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have a:=power (linear η low5) (2^0) 2;rw[uek,<-map_pow] at a;exact a
 have p : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have a:=power (linear η low5) (2^1) 2;rw[uek,<-map_pow] at a;exact a
 have i : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have a:=power (linear η low5) (2^2) 2;rw[uek,<-map_pow] at a;exact a
 have j : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have a:=power (linear η low5) (2^3) 2;rw[uek,<-map_pow] at a;exact a
 have d : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have a:=power (linear η low5) (2^4) 2;rw[uek,<-map_pow] at a;exact a
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[g,h,c,e,f,b,i,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG8 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[n,h,c,l,f,b,p,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick88 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[n,g,c,l,e,b,p,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG7 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[m,h,c,k,f,b,o,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick84 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[m,g,c,k,e,b,o,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
lemma tile1 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 112=η (elt 0x13b53ddb4f3c90de) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 104=η (elt 0xa69dafb38fba0489) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 88=η (elt 0x1b7e5f857c18f64f) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 100=η (elt 0x6d604ded2ffaa329) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 84=η (elt 0xf23baf14a4b90f18):=by
 have m : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have n : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have g : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have c : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have k : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have a:=power (linear η base52) (2^1) 1;rw[uek,<-map_pow] at a;exact a
 have l : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have a:=power (linear η base52) (2^2) 1;rw[uek,<-map_pow] at a;exact a
 have e : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have a:=power (linear η base52) (2^3) 1;rw[uek,<-map_pow] at a;exact a
 have f : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have a:=power (linear η base52) (2^4) 1;rw[uek,<-map_pow] at a;exact a
 have b : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have a:=power (linear η base52) (2^5) 1;rw[uek,<-map_pow] at a;exact a
 have o : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have a:=power (linear η low5) (2^1) 1;rw[uek,<-map_pow] at a;exact a
 have p : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have a:=power (linear η low5) (2^2) 1;rw[uek,<-map_pow] at a;exact a
 have i : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have a:=power (linear η low5) (2^3) 1;rw[uek,<-map_pow] at a;exact a
 have j : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have a:=power (linear η low5) (2^4) 1;rw[uek,<-map_pow] at a;exact a
 have d : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have a:=power (linear η low5) (2^5) 1;rw[uek,<-map_pow] at a;exact a
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[g,h,c,e,f,b,i,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG8 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[n,h,c,l,f,b,p,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick88 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[n,g,c,l,e,b,p,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG7 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[m,h,c,k,f,b,o,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick84 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[m,g,c,k,e,b,o,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
lemma tile2 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 112=η (elt 0x7271d91e0d3703d) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 104=η (elt 0xcdd434fd1da2447f) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 88=η (elt 0x790f49b0ad49312c) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 100=η (elt 0xbd131ac608dc17eb) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 84=η (elt 0x271ea27446dcb358):=by
 have m : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have n : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have g : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have c : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have k : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact uek η base52 2
 have l : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact uek η base52 3
 have e : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact uek η base52 4
 have f : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact uek η base52 5
 have b : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact uek η base52 6
 have o : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have a:=power (linear η low5) (2^0) 2;rw[uek,<-map_pow] at a;exact a
 have p : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have a:=power (linear η low5) (2^1) 2;rw[uek,<-map_pow] at a;exact a
 have i : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have a:=power (linear η low5) (2^2) 2;rw[uek,<-map_pow] at a;exact a
 have j : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have a:=power (linear η low5) (2^3) 2;rw[uek,<-map_pow] at a;exact a
 have d : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have a:=power (linear η low5) (2^4) 2;rw[uek,<-map_pow] at a;exact a
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[g,h,c,e,f,b,i,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[n,h,c,l,f,b,p,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[n,g,c,l,e,b,p,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[m,h,c,k,f,b,o,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[m,g,c,k,e,b,o,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
lemma tile3 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 112=η (elt 0x421c5b3bca1414e2) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 104=η (elt 0xf9bcae71ffa86b68) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 88=η (elt 0x7d2d53133d558965) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 100=η (elt 0xeb6d1256bd538f29) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 84=η (elt 0xe3d2e416aaed4aca):=by
 have m : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have n : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have g : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have c : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have k : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact uek η base52 2
 have l : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact uek η base52 3
 have e : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact uek η base52 4
 have f : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact uek η base52 5
 have b : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact uek η base52 6
 have o : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have a:=power (linear η low5) (2^1) 1;rw[uek,<-map_pow] at a;exact a
 have p : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have a:=power (linear η low5) (2^2) 1;rw[uek,<-map_pow] at a;exact a
 have i : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have a:=power (linear η low5) (2^3) 1;rw[uek,<-map_pow] at a;exact a
 have j : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have a:=power (linear η low5) (2^4) 1;rw[uek,<-map_pow] at a;exact a
 have d : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have a:=power (linear η low5) (2^5) 1;rw[uek,<-map_pow] at a;exact a
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[g,h,c,e,f,b,i,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[n,h,c,l,f,b,p,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[n,g,c,l,e,b,p,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[m,h,c,k,f,b,o,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[m,g,c,k,e,b,o,i,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
lemma tile4 (η:BF64 →+* F):
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 112=η (elt 0x92845402cea56d3) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 104=η (elt 0xaa433faf7114ebbf) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 88=η (elt 0x68a4fe0afc3a3db8) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 100=η (elt 0xdf4fa4767d163e18) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 84=η (elt 0xec5318a2434503ee):=by
 have k : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have l : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have e : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have f : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have b : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have m : ((linear η low5)).coeff 4=η ((atIndex low5 2)):=by
  exact uek η low5 2
 have o : ((linear η low5)).coeff 8=η ((atIndex low5 3)):=by
  exact uek η low5 3
 have g : ((linear η low5)).coeff 16=η ((atIndex low5 4)):=by
  exact uek η low5 4
 have i : ((linear η low5)).coeff 32=η ((atIndex low5 5)):=by
  exact uek η low5 5
 have c : ((linear η low5)).coeff 64=η ((atIndex low5 6)):=by
  exact uek η low5 6
 have n : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have a:=power (linear η low5) (2^1) 1;rw[uek,<-map_pow] at a;exact a
 have p : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have a:=power (linear η low5) (2^2) 1;rw[uek,<-map_pow] at a;exact a
 have h : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have a:=power (linear η low5) (2^3) 1;rw[uek,<-map_pow] at a;exact a
 have j : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have a:=power (linear η low5) (2^4) 1;rw[uek,<-map_pow] at a;exact a
 have d : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have a:=power (linear η low5) (2^5) 1;rw[uek,<-map_pow] at a;exact a
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[e,f,b,g,i,c,h,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[l,f,b,o,i,c,p,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[l,e,b,o,g,c,p,h,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[k,f,b,m,i,c,n,j,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[k,e,b,m,g,c,n,h,d,<-map_mul,<-map_add];exact congrArg η (by simp only[<- FastBF64.fastMul_eq,FastBF64.pow2_fast,FastBF64.pow4_fast,FastBF64.pow3_fast];decide +kernel)
lemma uDKu (η:BF64 →+* F)(x y z u v:F)(h0:x*η (elt 0xb34e5d428ff0f998)+y*η (elt 0x13b53ddb4f3c90de)+z*η (elt 0x7271d91e0d3703d)+u*η (elt 0x421c5b3bca1414e2)+v*η (elt 0x92845402cea56d3)=0)(h1:x*η (elt 0xd1127282e646374e)+y*η (elt 0xa69dafb38fba0489)+z*η (elt 0xcdd434fd1da2447f)+u*η (elt 0xf9bcae71ffa86b68)+v*η (elt 0xaa433faf7114ebbf)=0)(h2:x*η (elt 0xff3716f26a71d334)+y*η (elt 0x1b7e5f857c18f64f)+z*η (elt 0x790f49b0ad49312c)+u*η (elt 0x7d2d53133d558965)+v*η (elt 0x68a4fe0afc3a3db8)=0)(h3:x*η (elt 0x5577b354e3431ac6)+y*η (elt 0x6d604ded2ffaa329)+z*η (elt 0xbd131ac608dc17eb)+u*η (elt 0xeb6d1256bd538f29)+v*η (elt 0xdf4fa4767d163e18)=0)(h4:x*η (elt 0x9aaced43a3c017f3)+y*η (elt 0xf23baf14a4b90f18)+z*η (elt 0x271ea27446dcb358)+u*η (elt 0xe3d2e416aaed4aca)+v*η (elt 0xec5318a2434503ee)=0)
 :x=0/\y=0/\z=0/\u=0/\v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .have a:elt 0x1594588cf0f23a47*elt 0xb34e5d428ff0f998+elt 0x7563ea1f2061ad50*elt 0xd1127282e646374e+elt 0x519ef014f5b12dc8*elt 0xff3716f26a71d334+elt 0xf3da3095fd99a1a1*elt 0x5577b354e3431ac6+elt 0x60649bf9331aed79*elt 0x9aaced43a3c017f3=1:=by decide +kernel
  have b:elt 0x1594588cf0f23a47*elt 0x13b53ddb4f3c90de+elt 0x7563ea1f2061ad50*elt 0xa69dafb38fba0489+elt 0x519ef014f5b12dc8*elt 0x1b7e5f857c18f64f+elt 0xf3da3095fd99a1a1*elt 0x6d604ded2ffaa329+elt 0x60649bf9331aed79*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have c:elt 0x1594588cf0f23a47*elt 0x7271d91e0d3703d+elt 0x7563ea1f2061ad50*elt 0xcdd434fd1da2447f+elt 0x519ef014f5b12dc8*elt 0x790f49b0ad49312c+elt 0xf3da3095fd99a1a1*elt 0xbd131ac608dc17eb+elt 0x60649bf9331aed79*elt 0x271ea27446dcb358=0:=by decide +kernel
  have d:elt 0x1594588cf0f23a47*elt 0x421c5b3bca1414e2+elt 0x7563ea1f2061ad50*elt 0xf9bcae71ffa86b68+elt 0x519ef014f5b12dc8*elt 0x7d2d53133d558965+elt 0xf3da3095fd99a1a1*elt 0xeb6d1256bd538f29+elt 0x60649bf9331aed79*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e:elt 0x1594588cf0f23a47*elt 0x92845402cea56d3+elt 0x7563ea1f2061ad50*elt 0xaa433faf7114ebbf+elt 0x519ef014f5b12dc8*elt 0x68a4fe0afc3a3db8+elt 0xf3da3095fd99a1a1*elt 0xdf4fa4767d163e18+elt 0x60649bf9331aed79*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x1594588cf0f23a47)*η (elt 0xb34e5d428ff0f998)+η (elt 0x7563ea1f2061ad50)*η (elt 0xd1127282e646374e)+η (elt 0x519ef014f5b12dc8)*η (elt 0xff3716f26a71d334)+η (elt 0xf3da3095fd99a1a1)*η (elt 0x5577b354e3431ac6)+η (elt 0x60649bf9331aed79)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x1594588cf0f23a47)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x7563ea1f2061ad50)*η (elt 0xa69dafb38fba0489)+η (elt 0x519ef014f5b12dc8)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xf3da3095fd99a1a1)*η (elt 0x6d604ded2ffaa329)+η (elt 0x60649bf9331aed79)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x1594588cf0f23a47)*η (elt 0x7271d91e0d3703d)+η (elt 0x7563ea1f2061ad50)*η (elt 0xcdd434fd1da2447f)+η (elt 0x519ef014f5b12dc8)*η (elt 0x790f49b0ad49312c)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xbd131ac608dc17eb)+η (elt 0x60649bf9331aed79)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x1594588cf0f23a47)*η (elt 0x421c5b3bca1414e2)+η (elt 0x7563ea1f2061ad50)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x519ef014f5b12dc8)*η (elt 0x7d2d53133d558965)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xeb6d1256bd538f29)+η (elt 0x60649bf9331aed79)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x1594588cf0f23a47)*η (elt 0x92845402cea56d3)+η (elt 0x7563ea1f2061ad50)*η (elt 0xaa433faf7114ebbf)+η (elt 0x519ef014f5b12dc8)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xf3da3095fd99a1a1)*η (elt 0xdf4fa4767d163e18)+η (elt 0x60649bf9331aed79)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x1594588cf0f23a47) * h0 + η (elt 0x7563ea1f2061ad50) * h1 + η (elt 0x519ef014f5b12dc8) * h2 + η (elt 0xf3da3095fd99a1a1) * h3 + η (elt 0x60649bf9331aed79) * h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have a:elt 0x2f05a4e7dfca3371*elt 0xb34e5d428ff0f998+elt 0xecbf6f0f1553085f*elt 0xd1127282e646374e+elt 0xf13201d257ede874*elt 0xff3716f26a71d334+elt 0xd2d5628df6c675c*elt 0x5577b354e3431ac6+elt 0xebbdda38ba319af4*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have b:elt 0x2f05a4e7dfca3371*elt 0x13b53ddb4f3c90de+elt 0xecbf6f0f1553085f*elt 0xa69dafb38fba0489+elt 0xf13201d257ede874*elt 0x1b7e5f857c18f64f+elt 0xd2d5628df6c675c*elt 0x6d604ded2ffaa329+elt 0xebbdda38ba319af4*elt 0xf23baf14a4b90f18=1:=by decide +kernel
  have c:elt 0x2f05a4e7dfca3371*elt 0x7271d91e0d3703d+elt 0xecbf6f0f1553085f*elt 0xcdd434fd1da2447f+elt 0xf13201d257ede874*elt 0x790f49b0ad49312c+elt 0xd2d5628df6c675c*elt 0xbd131ac608dc17eb+elt 0xebbdda38ba319af4*elt 0x271ea27446dcb358=0:=by decide +kernel
  have d:elt 0x2f05a4e7dfca3371*elt 0x421c5b3bca1414e2+elt 0xecbf6f0f1553085f*elt 0xf9bcae71ffa86b68+elt 0xf13201d257ede874*elt 0x7d2d53133d558965+elt 0xd2d5628df6c675c*elt 0xeb6d1256bd538f29+elt 0xebbdda38ba319af4*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e:elt 0x2f05a4e7dfca3371*elt 0x92845402cea56d3+elt 0xecbf6f0f1553085f*elt 0xaa433faf7114ebbf+elt 0xf13201d257ede874*elt 0x68a4fe0afc3a3db8+elt 0xd2d5628df6c675c*elt 0xdf4fa4767d163e18+elt 0xebbdda38ba319af4*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x2f05a4e7dfca3371)*η (elt 0xb34e5d428ff0f998)+η (elt 0xecbf6f0f1553085f)*η (elt 0xd1127282e646374e)+η (elt 0xf13201d257ede874)*η (elt 0xff3716f26a71d334)+η (elt 0xd2d5628df6c675c)*η (elt 0x5577b354e3431ac6)+η (elt 0xebbdda38ba319af4)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x13b53ddb4f3c90de)+η (elt 0xecbf6f0f1553085f)*η (elt 0xa69dafb38fba0489)+η (elt 0xf13201d257ede874)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xd2d5628df6c675c)*η (elt 0x6d604ded2ffaa329)+η (elt 0xebbdda38ba319af4)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x7271d91e0d3703d)+η (elt 0xecbf6f0f1553085f)*η (elt 0xcdd434fd1da2447f)+η (elt 0xf13201d257ede874)*η (elt 0x790f49b0ad49312c)+η (elt 0xd2d5628df6c675c)*η (elt 0xbd131ac608dc17eb)+η (elt 0xebbdda38ba319af4)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x421c5b3bca1414e2)+η (elt 0xecbf6f0f1553085f)*η (elt 0xf9bcae71ffa86b68)+η (elt 0xf13201d257ede874)*η (elt 0x7d2d53133d558965)+η (elt 0xd2d5628df6c675c)*η (elt 0xeb6d1256bd538f29)+η (elt 0xebbdda38ba319af4)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x2f05a4e7dfca3371)*η (elt 0x92845402cea56d3)+η (elt 0xecbf6f0f1553085f)*η (elt 0xaa433faf7114ebbf)+η (elt 0xf13201d257ede874)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xd2d5628df6c675c)*η (elt 0xdf4fa4767d163e18)+η (elt 0xebbdda38ba319af4)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x2f05a4e7dfca3371) * h0 + η (elt 0xecbf6f0f1553085f) * h1 + η (elt 0xf13201d257ede874) * h2 + η (elt 0xd2d5628df6c675c) * h3 + η (elt 0xebbdda38ba319af4) * h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have a:elt 0x19ab01a85ca69f9a*elt 0xb34e5d428ff0f998+elt 0x4ff4355c55e21f9a*elt 0xd1127282e646374e+elt 0x7ffa5afdbab572ef*elt 0xff3716f26a71d334+elt 0xf8b47d069758601d*elt 0x5577b354e3431ac6+elt 0x2deeba7637e2e7e2*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have b:elt 0x19ab01a85ca69f9a*elt 0x13b53ddb4f3c90de+elt 0x4ff4355c55e21f9a*elt 0xa69dafb38fba0489+elt 0x7ffa5afdbab572ef*elt 0x1b7e5f857c18f64f+elt 0xf8b47d069758601d*elt 0x6d604ded2ffaa329+elt 0x2deeba7637e2e7e2*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have c:elt 0x19ab01a85ca69f9a*elt 0x7271d91e0d3703d+elt 0x4ff4355c55e21f9a*elt 0xcdd434fd1da2447f+elt 0x7ffa5afdbab572ef*elt 0x790f49b0ad49312c+elt 0xf8b47d069758601d*elt 0xbd131ac608dc17eb+elt 0x2deeba7637e2e7e2*elt 0x271ea27446dcb358=1:=by decide +kernel
  have d:elt 0x19ab01a85ca69f9a*elt 0x421c5b3bca1414e2+elt 0x4ff4355c55e21f9a*elt 0xf9bcae71ffa86b68+elt 0x7ffa5afdbab572ef*elt 0x7d2d53133d558965+elt 0xf8b47d069758601d*elt 0xeb6d1256bd538f29+elt 0x2deeba7637e2e7e2*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e:elt 0x19ab01a85ca69f9a*elt 0x92845402cea56d3+elt 0x4ff4355c55e21f9a*elt 0xaa433faf7114ebbf+elt 0x7ffa5afdbab572ef*elt 0x68a4fe0afc3a3db8+elt 0xf8b47d069758601d*elt 0xdf4fa4767d163e18+elt 0x2deeba7637e2e7e2*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x19ab01a85ca69f9a)*η (elt 0xb34e5d428ff0f998)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xd1127282e646374e)+η (elt 0x7ffa5afdbab572ef)*η (elt 0xff3716f26a71d334)+η (elt 0xf8b47d069758601d)*η (elt 0x5577b354e3431ac6)+η (elt 0x2deeba7637e2e7e2)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xa69dafb38fba0489)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xf8b47d069758601d)*η (elt 0x6d604ded2ffaa329)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x7271d91e0d3703d)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xcdd434fd1da2447f)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x790f49b0ad49312c)+η (elt 0xf8b47d069758601d)*η (elt 0xbd131ac608dc17eb)+η (elt 0x2deeba7637e2e7e2)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x421c5b3bca1414e2)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x7d2d53133d558965)+η (elt 0xf8b47d069758601d)*η (elt 0xeb6d1256bd538f29)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x19ab01a85ca69f9a)*η (elt 0x92845402cea56d3)+η (elt 0x4ff4355c55e21f9a)*η (elt 0xaa433faf7114ebbf)+η (elt 0x7ffa5afdbab572ef)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xf8b47d069758601d)*η (elt 0xdf4fa4767d163e18)+η (elt 0x2deeba7637e2e7e2)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x19ab01a85ca69f9a) * h0 + η (elt 0x4ff4355c55e21f9a) * h1 + η (elt 0x7ffa5afdbab572ef) * h2 + η (elt 0xf8b47d069758601d) * h3 + η (elt 0x2deeba7637e2e7e2) * h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have a:elt 0x402fb0a0399bdf9b*elt 0xb34e5d428ff0f998+elt 0x558bb74c8bcce738*elt 0xd1127282e646374e+elt 0x992902f60045878d*elt 0xff3716f26a71d334+elt 0x6e562f002de5d07d*elt 0x5577b354e3431ac6+elt 0xed1a23bdf1cf956f*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have b:elt 0x402fb0a0399bdf9b*elt 0x13b53ddb4f3c90de+elt 0x558bb74c8bcce738*elt 0xa69dafb38fba0489+elt 0x992902f60045878d*elt 0x1b7e5f857c18f64f+elt 0x6e562f002de5d07d*elt 0x6d604ded2ffaa329+elt 0xed1a23bdf1cf956f*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have c:elt 0x402fb0a0399bdf9b*elt 0x7271d91e0d3703d+elt 0x558bb74c8bcce738*elt 0xcdd434fd1da2447f+elt 0x992902f60045878d*elt 0x790f49b0ad49312c+elt 0x6e562f002de5d07d*elt 0xbd131ac608dc17eb+elt 0xed1a23bdf1cf956f*elt 0x271ea27446dcb358=0:=by decide +kernel
  have d:elt 0x402fb0a0399bdf9b*elt 0x421c5b3bca1414e2+elt 0x558bb74c8bcce738*elt 0xf9bcae71ffa86b68+elt 0x992902f60045878d*elt 0x7d2d53133d558965+elt 0x6e562f002de5d07d*elt 0xeb6d1256bd538f29+elt 0xed1a23bdf1cf956f*elt 0xe3d2e416aaed4aca=1:=by decide +kernel
  have e:elt 0x402fb0a0399bdf9b*elt 0x92845402cea56d3+elt 0x558bb74c8bcce738*elt 0xaa433faf7114ebbf+elt 0x992902f60045878d*elt 0x68a4fe0afc3a3db8+elt 0x6e562f002de5d07d*elt 0xdf4fa4767d163e18+elt 0xed1a23bdf1cf956f*elt 0xec5318a2434503ee=0:=by decide +kernel
  have g:x*(η (elt 0x402fb0a0399bdf9b)*η (elt 0xb34e5d428ff0f998)+η (elt 0x558bb74c8bcce738)*η (elt 0xd1127282e646374e)+η (elt 0x992902f60045878d)*η (elt 0xff3716f26a71d334)+η (elt 0x6e562f002de5d07d)*η (elt 0x5577b354e3431ac6)+η (elt 0xed1a23bdf1cf956f)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x558bb74c8bcce738)*η (elt 0xa69dafb38fba0489)+η (elt 0x992902f60045878d)*η (elt 0x1b7e5f857c18f64f)+η (elt 0x6e562f002de5d07d)*η (elt 0x6d604ded2ffaa329)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x7271d91e0d3703d)+η (elt 0x558bb74c8bcce738)*η (elt 0xcdd434fd1da2447f)+η (elt 0x992902f60045878d)*η (elt 0x790f49b0ad49312c)+η (elt 0x6e562f002de5d07d)*η (elt 0xbd131ac608dc17eb)+η (elt 0xed1a23bdf1cf956f)*η (elt 0x271ea27446dcb358))+u*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x421c5b3bca1414e2)+η (elt 0x558bb74c8bcce738)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x992902f60045878d)*η (elt 0x7d2d53133d558965)+η (elt 0x6e562f002de5d07d)*η (elt 0xeb6d1256bd538f29)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0x402fb0a0399bdf9b)*η (elt 0x92845402cea56d3)+η (elt 0x558bb74c8bcce738)*η (elt 0xaa433faf7114ebbf)+η (elt 0x992902f60045878d)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0x6e562f002de5d07d)*η (elt 0xdf4fa4767d163e18)+η (elt 0xed1a23bdf1cf956f)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0x402fb0a0399bdf9b) * h0 + η (elt 0x558bb74c8bcce738) * h1 + η (elt 0x992902f60045878d) * h2 + η (elt 0x6e562f002de5d07d) * h3 + η (elt 0xed1a23bdf1cf956f) * h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have a:elt 0xe2467fdeb68bdd15*elt 0xb34e5d428ff0f998+elt 0x73d9725be84250fc*elt 0xd1127282e646374e+elt 0x48f7007d21da8087*elt 0xff3716f26a71d334+elt 0xe1a4d513af01c20b*elt 0x5577b354e3431ac6+elt 0x3c66ef22323f63d4*elt 0x9aaced43a3c017f3=0:=by decide +kernel
  have b:elt 0xe2467fdeb68bdd15*elt 0x13b53ddb4f3c90de+elt 0x73d9725be84250fc*elt 0xa69dafb38fba0489+elt 0x48f7007d21da8087*elt 0x1b7e5f857c18f64f+elt 0xe1a4d513af01c20b*elt 0x6d604ded2ffaa329+elt 0x3c66ef22323f63d4*elt 0xf23baf14a4b90f18=0:=by decide +kernel
  have c:elt 0xe2467fdeb68bdd15*elt 0x7271d91e0d3703d+elt 0x73d9725be84250fc*elt 0xcdd434fd1da2447f+elt 0x48f7007d21da8087*elt 0x790f49b0ad49312c+elt 0xe1a4d513af01c20b*elt 0xbd131ac608dc17eb+elt 0x3c66ef22323f63d4*elt 0x271ea27446dcb358=0:=by decide +kernel
  have d:elt 0xe2467fdeb68bdd15*elt 0x421c5b3bca1414e2+elt 0x73d9725be84250fc*elt 0xf9bcae71ffa86b68+elt 0x48f7007d21da8087*elt 0x7d2d53133d558965+elt 0xe1a4d513af01c20b*elt 0xeb6d1256bd538f29+elt 0x3c66ef22323f63d4*elt 0xe3d2e416aaed4aca=0:=by decide +kernel
  have e:elt 0xe2467fdeb68bdd15*elt 0x92845402cea56d3+elt 0x73d9725be84250fc*elt 0xaa433faf7114ebbf+elt 0x48f7007d21da8087*elt 0x68a4fe0afc3a3db8+elt 0xe1a4d513af01c20b*elt 0xdf4fa4767d163e18+elt 0x3c66ef22323f63d4*elt 0xec5318a2434503ee=1:=by decide +kernel
  have g:x*(η (elt 0xe2467fdeb68bdd15)*η (elt 0xb34e5d428ff0f998)+η (elt 0x73d9725be84250fc)*η (elt 0xd1127282e646374e)+η (elt 0x48f7007d21da8087)*η (elt 0xff3716f26a71d334)+η (elt 0xe1a4d513af01c20b)*η (elt 0x5577b354e3431ac6)+η (elt 0x3c66ef22323f63d4)*η (elt 0x9aaced43a3c017f3))+y*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x13b53ddb4f3c90de)+η (elt 0x73d9725be84250fc)*η (elt 0xa69dafb38fba0489)+η (elt 0x48f7007d21da8087)*η (elt 0x1b7e5f857c18f64f)+η (elt 0xe1a4d513af01c20b)*η (elt 0x6d604ded2ffaa329)+η (elt 0x3c66ef22323f63d4)*η (elt 0xf23baf14a4b90f18))+z*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x7271d91e0d3703d)+η (elt 0x73d9725be84250fc)*η (elt 0xcdd434fd1da2447f)+η (elt 0x48f7007d21da8087)*η (elt 0x790f49b0ad49312c)+η (elt 0xe1a4d513af01c20b)*η (elt 0xbd131ac608dc17eb)+η (elt 0x3c66ef22323f63d4)*η (elt 0x271ea27446dcb358))+u*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x421c5b3bca1414e2)+η (elt 0x73d9725be84250fc)*η (elt 0xf9bcae71ffa86b68)+η (elt 0x48f7007d21da8087)*η (elt 0x7d2d53133d558965)+η (elt 0xe1a4d513af01c20b)*η (elt 0xeb6d1256bd538f29)+η (elt 0x3c66ef22323f63d4)*η (elt 0xe3d2e416aaed4aca))+v*(η (elt 0xe2467fdeb68bdd15)*η (elt 0x92845402cea56d3)+η (elt 0x73d9725be84250fc)*η (elt 0xaa433faf7114ebbf)+η (elt 0x48f7007d21da8087)*η (elt 0x68a4fe0afc3a3db8)+η (elt 0xe1a4d513af01c20b)*η (elt 0xdf4fa4767d163e18)+η (elt 0x3c66ef22323f63d4)*η (elt 0xec5318a2434503ee))=0:=by
   linear_combination η (elt 0xe2467fdeb68bdd15) * h0 + η (elt 0x73d9725be84250fc) * h1 + η (elt 0x48f7007d21da8087) * h2 + η (elt 0xe1a4d513af01c20b) * h3 + η (elt 0x3c66ef22323f63d4) * h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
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
private def unitBit (x:ℕ):Prop:=x<=4\/x=8\/x=16\/x=32\/x=64
private lemma stepBit {p:F[X]}(b:Sparse p) {n:ℕ}(h:p.coeff n≠0):
  ∃i j:ℕ,unitBit i /\ (j=0\/i=0) /\ n=128*j+i:=by
 by_cases c:n<128
 .exact ⟨n,0,by have:=bits b h c;unfold unitBit;omega,Or.inl rfl,by omega⟩
 obtain ⟨i,rfl⟩:=b n (by omega) h
 have a:7<= i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt c)
 obtain ⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a;exact ⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
lemma stepTop {a b:F[X]} {n:ℕ}(h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i<=a.natDegree /\ n=128*j+i:=by
 obtain ⟨i,k,e,hi,hk⟩:=factor h;obtain ⟨j,hj,_⟩:=uiL b 7 k hk;norm_num at hj;exact ⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private lemma radix1 {p:F[X]}(a:Sparse p) {k:ℕ}(b:(p).coeff k≠0):
  ∃p j:ℕ,unitBit p/\(j=0\/p=0)/\k=128*j+p:=by
 exact stepBit a b
private lemma radix2 {p q:F[X]}(a:Sparse p)(b:Sparse q) {k:ℕ}(c:(p*q).coeff k≠0):
  ∃p q j:ℕ,unitBit p/\unitBit q/\(j=0\/p=0\/q=0)/\k=128*j+p+q:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor c;obtain ⟨p₀,j,p₁,z₁,ej⟩:=radix1 a hx;obtain ⟨q₀,d,q₁,z₂,ed⟩:=stepBit b hy;exact ⟨p₀,q₀,j+d,p₁,q₁,by omega,by omega⟩
private lemma radix3 {p q r:F[X]}(a:Sparse p)(b:Sparse q)(c:Sparse r) {k:ℕ}(f:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,unitBit p/\unitBit q/\unitBit r/\(j=0\/p=0\/q=0\/r=0)/\k=128*j+p+q+r:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor f;obtain ⟨p₀,q₀,j,p₁,q₁,z₁,ej⟩:=radix2 a b hx;obtain ⟨r₀,d,r₁,z₂,ed⟩:=stepBit c hy;exact ⟨p₀,q₀,r₀,j+d,p₁,q₁,r₁,by omega,by omega⟩
def Digit (i:ℕ):Prop:=i=112\/i=104\/i=88\/i=100\/i=84
lemma dead2 {a p q:F[X]}(k:a.natDegree<=3)(e:Sparse p)(f:Sparse q)(b:F[X])(m n i:ℕ)(h:n<=3)(c:Digit i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz;obtain ⟨u,j,hu,ex⟩:=stepTop hx;obtain ⟨v,w,d,hv,hw,_,ey⟩:=radix2 e f hy;unfold unitBit at hv hw;unfold Digit at c;have g:j+d=m:=by omega
 omega
lemma dead1 {a p:F[X]}(g:a.natDegree<=4)(e:Sparse p)(b:F[X])(m n i:ℕ)(f:n<=3)(c:Digit i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz;obtain ⟨u,j,hu,ex⟩:=stepTop hx;obtain ⟨v,d,hv,_,ey⟩:=stepBit e hy;unfold unitBit at hv;unfold Digit at c;omega
private lemma arithmetic (x y z d u j n m i:ℕ)(b:unitBit x)(c:unitBit y)(e:unitBit z)(f:d=0\/x=0\/y=0\/z=0)(a:Digit i)(p:u<=3)(k:n<=3)(q:128*j+u<=n+128*m)(l:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m/\128*d+x+y+z=i:=by
 unfold unitBit at b c e;unfold Digit at a;have x1:x<=64:=by clear*-b;omega
 have r:y<=64:=by clear*-c;omega
 have s:z<=64:=by clear*-e;omega
 have g:j+d=m:=by omega
 have top:x+y+z=i:=by
  rcases a with rfl|rfl|rfl|rfl|rfl<;>omega
 have o:d=0:=by
  rcases f with h|h|h|h
  .exact h
  all_goals rcases a with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
lemma uAE2 {a p q r:F[X]}(k:a.natDegree<=3)(l:Sparse p)(o:Sparse q)(s:Sparse r)(b:F[X])(m n i:ℕ)(f:n<=3)(g:Digit i)(t:(a*b^128).natDegree<=n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 .rintro ⟨x,y⟩ mem outside
  have eq:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra nz
  have c:(a*b^128).coeff x≠0:=left_ne_zero_of_mul nz;obtain ⟨u,j,hu,ex⟩:=stepTop c;obtain ⟨x0,y0,z0,d,vx,vy,vz,rest,ey⟩:=radix3 l o s (right_ne_zero_of_mul nz:(p*q*r).coeff y≠0);have e: x<=n+128*m:=(le_natDegree_of_ne_zero c).trans t;apply outside;rw[Prod.mk.injEq,ex,ey];exact arithmetic _ _ _ _ _ _ _ _ _ vx vy vz rest g (hu.trans k) f (ex ▸ e) (by rw[<-ex,<-ey];exact eq)
 .intro h;exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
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
lemma uCEY (e:obstruction a b c d f g h y l):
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
 unfold obstruction at e;rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at e;have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7;rw[z];linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) e
lemma read65
 (v:a.natDegree<=3)(p:b.natDegree<=3)(x:c.natDegree<=3)(w:d.natDegree<=3)(q:f.natDegree<=3)(z:g.natDegree<=4)(sh:Sparse h)(t:Sparse y)(s:Sparse l)(eq:obstruction a b c d f g h y l)(m n i:ℕ)(e:n<=3)(j:Digit i)(l0:(a*(a^2)^128).natDegree<=n+128*m)(l1:(a*(b^2)^128).natDegree<=n+128*m)(l2:(b*(a^2)^128).natDegree<=n+128*m)(l3:(b*(b^2)^128).natDegree<=n+128*m)(l4:(b*(a*f+b*d)^128).natDegree<=n+128*m)
 : (a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
    (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
    (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
    (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
    (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have k:Sparse (1:F[X]):=u1C (by simp)
 have yy:Sparse (y^2):=t.twist 1;have o:Sparse (l^2):=s.twist 1;have r:Sparse (l^4):=s.twist 2;have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (uCEY eq)
 simp only[coeff_add,
  coeff_zero,
  uAE2 v sh yy r (a^2) m n i e j l0,
  uAE2 v sh yy o (b^2) m n i e j l1,
  uAE2 p sh t r (a^2) m n i e j l2,
  uAE2 p sh t o (b^2) m n i e j l3,
  uAE2 p sh s o (a*f+b*d) m n i e j l4,
  dead2 v sh yy (c^2) m n i e j,
  dead2 w yy r (a^2) m n i e j,
  dead2 w yy o (b^2) m n i e j,
  dead2 w yy k (c^2) m n i e j,
  dead2 p sh t (c^2) m n i e j,
  dead2 q t r (a^2) m n i e j,
  dead2 q t o (b^2) m n i e j,
  dead2 q t k (c^2) m n i e j,
  dead2 x sh r (a^2) m n i e j,
  dead2 x sh o (b^2) m n i e j,
  dead2 x sh k (c^2) m n i e j,
  dead1 z r (a^2) m n i e j,
  dead1 z o (b^2) m n i e j,
  dead1 z k (c^2) m n i e j,
  dead2 v sh r (d^2) m n i e j,
  dead2 v sh o (f^2) m n i e j,
  dead2 v sh k (g^2) m n i e j,
  dead2 w r k (d^2) m n i e j,
  dead2 w o k (f^2) m n i e j,
  dead2 w k k (g^2) m n i e j,
  dead2 p sh r (a*d) m n i e j,
  dead2 p sh o (a*g) m n i e j,
  dead2 p sh o (b*f) m n i e j,
  dead2 p sh s (b*g) m n i e j,
  dead2 p sh o (c*d) m n i e j,
  dead2 p sh s (c*f) m n i e j,
  dead2 p sh k (c*g) m n i e j,
  dead2 q r k (a*d) m n i e j,
  dead2 q o k (a*g) m n i e j,
  dead2 q o k (b*f) m n i e j,
  dead2 q s k (b*g) m n i e j,
  dead2 q o k (c*d) m n i e j,
  dead2 q s k (c*f) m n i e j,
  dead2 q k k (c*g) m n i e j,
  dead2 q s o (a*f+b*d) m n i e j,add_zero] at g0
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
private lemma shape {a:F[X]}(d:a.natDegree<=3)(b:F[X]):
    ∃ m n:ℕ,n<=3 /\ (a*b^128).natDegree=n+128*m:=by
 by_cases c:a*b^128=0
 .exact ⟨0,0,by decide,by simp [c]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp c;exact ⟨b.natDegree,a.natDegree,d,by rw[natDegree_mul ax bx,natDegree_pow]⟩
lemma uDHC (η:BF64 →+* F) {a b c d f g:F[X]}(k:a.natDegree<=3)(j:b.natDegree<=3)(v:c.natDegree<=3)(x:d.natDegree<=3)(y:f.natDegree<=3)(hg:g.natDegree<=4)(nz:a≠0\/b≠0)(t:obstruction a b c d f g (linear η top52) (linear η base52) (linear η low5)): False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne;obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have cap:∀ p∈S,p.natDegree<=w.natDegree:=by
  intro p h
  by_cases z:p=0
  .simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only[S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n<=3 /\ w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  .exact shape k _
  .exact shape k _
  .exact shape j _
  .exact shape j _
  .exact shape j _
 rw[en] at cap
 have e:=fun i (hi:Digit i)=>read65 k j v x y hg (ueW η top52)
  (ueW η base52) (ueW η low5) t m n i cn hi
  (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S]))
 obtain ⟨p00,p01,p02,p03,p04⟩:=tile0 η;obtain ⟨p10,p11,p12,p13,p14⟩:=tile1 η;obtain ⟨p20,p21,p22,p23,p24⟩:=tile2 η;obtain ⟨p30,p31,p32,p33,p34⟩:=tile3 η;obtain ⟨p40,p41,p42,p43,p44⟩:=tile4 η;have l:=e 112 (by unfold Digit;decide)
 rw[p00,p10,p20,p30,p40] at l;have o:=e 104 (by unfold Digit;decide)
 rw[p01,p11,p21,p31,p41] at o;have q:=e 88 (by unfold Digit;decide)
 rw[p02,p12,p22,p32,p42] at q;have r:=e 100 (by unfold Digit;decide)
 rw[p03,p13,p23,p33,p43] at r;have s:=e 84 (by unfold Digit;decide)
 rw[p04,p14,p24,p34,p44] at s;obtain ⟨z0,z1,z2,z3,z4⟩:=uDKu η _ _ _ _ _ l o q r s;apply leadingCoeff_ne_zero.mpr nz';change w.coeff w.natDegree=0;rw[en];rcases inside with rfl|rfl|rfl|rfl|rfl
 .exact z0
 .exact z1
 .exact z2
 .exact z3
 .exact z4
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
def form65 (a b c x y:F[X]):F[X]:=a*x^2+b*x*y+c*y^2
private lemma uAXK {x y a r:F[X]}(b:IsCoprime y x)(dy:1200<y.natDegree)(c:a.natDegree<=1200)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans c)
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩
private lemma uArs {a b c d f x y:F[X]}(e:IsCoprime y x)(dy:1200<y.natDegree)(g:a.natDegree<=1200)(db:b.natDegree<=1200)(h:c.natDegree<=1200)(i:d.natDegree<=1200)(k:f.natDegree<=1200)(j:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=uAXK (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) e dy g 4 (by linear_combination j)
 obtain ⟨zb,z⟩:=uAXK (r:=c*x^2+d*x*y+f*y^2) e dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=uAXK (r:=d*x+f*y) e dy h 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=uAXK (r:=f) e dy i 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
lemma uDc9 {A B C₀ D E G a b c d f g x y:F[X]}(cp:IsCoprime y x)(top:1200<max x.natDegree y.natDegree)(n:A.natDegree<=600)(o:B.natDegree<=600)(m:C₀.natDegree<=600)(p:D.natDegree<=600)(q:E.natDegree<=600)(r:G.natDegree<=600)(s:a.natDegree<=600)(db:b.natDegree<=600)(t:c.natDegree<=600)(v:d.natDegree<=600)(w:f.natDegree<=600)(dg:g.natDegree<=600)(eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y)(l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *;let e:=(A*d)-(D*a)
 have h0:e.natDegree<=1200:=by
  unfold e;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add n v))
  .exact (natDegree_mul_le.trans (Nat.add_le_add p s))
 let h:=(A*f+B*d)-(D*b+E*a)
 have h1:h.natDegree<=1200:=by
  unfold h;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add n w)) (natDegree_mul_le.trans (Nat.add_le_add o v))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p db)) (natDegree_mul_le.trans (Nat.add_le_add q s))))
 let i:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:i.natDegree<=1200:=by
  unfold i;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add n dg)) (natDegree_mul_le.trans (Nat.add_le_add o w)))) (natDegree_mul_le.trans (Nat.add_le_add m v))))
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p t)) (natDegree_mul_le.trans (Nat.add_le_add q db)))) (natDegree_mul_le.trans (Nat.add_le_add r s))))
 let j:=(B*g+C₀*f)-(E*c+G*b)
 have h3:j.natDegree<=1200:=by
  unfold j;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o dg)) (natDegree_mul_le.trans (Nat.add_le_add m w))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q t)) (natDegree_mul_le.trans (Nat.add_le_add r db))))
 let k:=(C₀*g)-(G*c)
 have h4:k.natDegree<=1200:=by
  unfold k;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add m dg))
  .exact (natDegree_mul_le.trans (Nat.add_le_add r t))
 have z:e=0/\h=0/\i=0/\j=0/\k=0:=by
  rcases lt_max_iff.mp top with u|u
  .obtain ⟨z4,z3,z2,z1,z0⟩:=uArs cp.symm u h4 h3 h2 h1 h0 (by
    unfold e h i j k;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uArs cp u h0 h1 h2 h3 h4;unfold e h i j k;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z;unfold e at z0;unfold h at z1;unfold i at z2;unfold j at z3;unfold k at z4;linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJQuart65

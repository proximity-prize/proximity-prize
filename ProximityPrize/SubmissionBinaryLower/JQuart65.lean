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
theorem tile0 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 112=η (elt 12920366921436690840) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 104=η (elt 15065229610042406734) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 88=η (elt 18390192833814450996) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 100=η (elt 6158588192623893190) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 84=η (elt 11145544052601001971):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG8 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick88 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow2,h4low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG7 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick84 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow2,h4low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
theorem tile1 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 112=η (elt 1420109269641760990) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 104=η (elt 12005945367384949897) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 88=η (elt 1981125913006896719) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 100=η (elt 7881385029005910825) /\
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 84=η (elt 17454737284002287384):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG8 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick88 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG7 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick84 (ueW η top52) (show Sparse ((linear η base52)^2) from (ueW η base52).twist 1) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
theorem tile2 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 112=η (elt 515413194736627773) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 104=η (elt 14831537734566429823) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 88=η (elt 8723272026410266924) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 100=η (elt 13624262735580370923) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 84=η (elt 2818869037069284184):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact uek η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact uek η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact uek η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact uek η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact uek η base52 6
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow2,h4low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow2,h5low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^4) from (ueW η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow2,h4low5pow2,h6low5pow2,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
theorem tile3 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 112=η (elt 4763782818202653922) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 104=η (elt 17995450015709424488) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 88=η (elt 9019956970791471461) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 100=η (elt 16964235535127383849) /\
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 84=η (elt 16416434377726970570):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact uek η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact uek η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact uek η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact uek η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact uek η base52 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η base52) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
theorem tile4 (η:BF64 →+* F):
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 112=η (elt 659853487343556307) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 104=η (elt 12268719832636386239) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 88=η (elt 7540430999259856312) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 100=η (elt 16091260822429777432) /\
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 84=η (elt 17028981701210342382):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact uek η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact uek η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact uek η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact uek η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact uek η top52 6
 have h2low5pow0 : ((linear η low5)).coeff 4=η ((atIndex low5 2)):=by
  exact uek η low5 2
 have h3low5pow0 : ((linear η low5)).coeff 8=η ((atIndex low5 3)):=by
  exact uek η low5 3
 have h4low5pow0 : ((linear η low5)).coeff 16=η ((atIndex low5 4)):=by
  exact uek η low5 4
 have h5low5pow0 : ((linear η low5)).coeff 32=η ((atIndex low5 5)):=by
  exact uek η low5 5
 have h6low5pow0 : ((linear η low5)).coeff 64=η ((atIndex low5 6)):=by
  exact uek η low5 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[uAG9 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4low5pow0,h5low5pow0,h6low5pow0,h4low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG8 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3low5pow0,h5low5pow0,h6low5pow0,h3low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick88 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3low5pow0,h4low5pow0,h6low5pow0,h3low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[uAG7 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2low5pow0,h5low5pow0,h6low5pow0,h2low5pow1,h5low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
 .rw[pick84 (ueW η top52) (ueW η low5) (show Sparse ((linear η low5)^2) from (ueW η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2low5pow0,h4low5pow0,h6low5pow0,h2low5pow1,h4low5pow1,h6low5pow1,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<- FastBF64.fastMul_eq, FastBF64.pow2_fast, FastBF64.pow4_fast, FastBF64.pow3_fast]; decide +kernel)
theorem uDKu (η:BF64 →+* F) (x y z u v:F)
 (h0:x*η (elt 12920366921436690840)+y*η (elt 1420109269641760990)+z*η (elt 515413194736627773)+u*η (elt 4763782818202653922)+v*η (elt 659853487343556307)=0)
 (h1:x*η (elt 15065229610042406734)+y*η (elt 12005945367384949897)+z*η (elt 14831537734566429823)+u*η (elt 17995450015709424488)+v*η (elt 12268719832636386239)=0)
 (h2:x*η (elt 18390192833814450996)+y*η (elt 1981125913006896719)+z*η (elt 8723272026410266924)+u*η (elt 9019956970791471461)+v*η (elt 7540430999259856312)=0)
 (h3:x*η (elt 6158588192623893190)+y*η (elt 7881385029005910825)+z*η (elt 13624262735580370923)+u*η (elt 16964235535127383849)+v*η (elt 16091260822429777432)=0)
 (h4:x*η (elt 11145544052601001971)+y*η (elt 17454737284002287384)+z*η (elt 2818869037069284184)+u*η (elt 16416434377726970570)+v*η (elt 17028981701210342382)=0)
 :x=0/\y=0/\z=0/\u=0/\v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .have e0:elt 1554965133710735943*elt 12920366921436690840+elt 8458861944540081488*elt 15065229610042406734+elt 5881402136204488136*elt 18390192833814450996+elt 17571410316902375841*elt 6158588192623893190+elt 6945848019918712185*elt 11145544052601001971=1:=by decide +kernel
  have e1:elt 1554965133710735943*elt 1420109269641760990+elt 8458861944540081488*elt 12005945367384949897+elt 5881402136204488136*elt 1981125913006896719+elt 17571410316902375841*elt 7881385029005910825+elt 6945848019918712185*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1554965133710735943*elt 515413194736627773+elt 8458861944540081488*elt 14831537734566429823+elt 5881402136204488136*elt 8723272026410266924+elt 17571410316902375841*elt 13624262735580370923+elt 6945848019918712185*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 1554965133710735943*elt 4763782818202653922+elt 8458861944540081488*elt 17995450015709424488+elt 5881402136204488136*elt 9019956970791471461+elt 17571410316902375841*elt 16964235535127383849+elt 6945848019918712185*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1554965133710735943*elt 659853487343556307+elt 8458861944540081488*elt 12268719832636386239+elt 5881402136204488136*elt 7540430999259856312+elt 17571410316902375841*elt 16091260822429777432+elt 6945848019918712185*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1554965133710735943)*η (elt 12920366921436690840)+η (elt 8458861944540081488)*η (elt 15065229610042406734)+η (elt 5881402136204488136)*η (elt 18390192833814450996)+η (elt 17571410316902375841)*η (elt 6158588192623893190)+η (elt 6945848019918712185)*η (elt 11145544052601001971))+y*(η (elt 1554965133710735943)*η (elt 1420109269641760990)+η (elt 8458861944540081488)*η (elt 12005945367384949897)+η (elt 5881402136204488136)*η (elt 1981125913006896719)+η (elt 17571410316902375841)*η (elt 7881385029005910825)+η (elt 6945848019918712185)*η (elt 17454737284002287384))+z*(η (elt 1554965133710735943)*η (elt 515413194736627773)+η (elt 8458861944540081488)*η (elt 14831537734566429823)+η (elt 5881402136204488136)*η (elt 8723272026410266924)+η (elt 17571410316902375841)*η (elt 13624262735580370923)+η (elt 6945848019918712185)*η (elt 2818869037069284184))+u*(η (elt 1554965133710735943)*η (elt 4763782818202653922)+η (elt 8458861944540081488)*η (elt 17995450015709424488)+η (elt 5881402136204488136)*η (elt 9019956970791471461)+η (elt 17571410316902375841)*η (elt 16964235535127383849)+η (elt 6945848019918712185)*η (elt 16416434377726970570))+v*(η (elt 1554965133710735943)*η (elt 659853487343556307)+η (elt 8458861944540081488)*η (elt 12268719832636386239)+η (elt 5881402136204488136)*η (elt 7540430999259856312)+η (elt 17571410316902375841)*η (elt 16091260822429777432)+η (elt 6945848019918712185)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1554965133710735943) * h0 + η (elt 8458861944540081488) * h1 + η (elt 5881402136204488136) * h2 + η (elt 17571410316902375841) * h3 + η (elt 6945848019918712185) * h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:elt 3388295610465137521*elt 12920366921436690840+elt 17059476024075683935*elt 15065229610042406734+elt 17379955914906134644*elt 18390192833814450996+elt 949509829992146780*elt 6158588192623893190+elt 16986973306688215796*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 3388295610465137521*elt 1420109269641760990+elt 17059476024075683935*elt 12005945367384949897+elt 17379955914906134644*elt 1981125913006896719+elt 949509829992146780*elt 7881385029005910825+elt 16986973306688215796*elt 17454737284002287384=1:=by decide +kernel
  have e2:elt 3388295610465137521*elt 515413194736627773+elt 17059476024075683935*elt 14831537734566429823+elt 17379955914906134644*elt 8723272026410266924+elt 949509829992146780*elt 13624262735580370923+elt 16986973306688215796*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 3388295610465137521*elt 4763782818202653922+elt 17059476024075683935*elt 17995450015709424488+elt 17379955914906134644*elt 9019956970791471461+elt 949509829992146780*elt 16964235535127383849+elt 16986973306688215796*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 3388295610465137521*elt 659853487343556307+elt 17059476024075683935*elt 12268719832636386239+elt 17379955914906134644*elt 7540430999259856312+elt 949509829992146780*elt 16091260822429777432+elt 16986973306688215796*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 3388295610465137521)*η (elt 12920366921436690840)+η (elt 17059476024075683935)*η (elt 15065229610042406734)+η (elt 17379955914906134644)*η (elt 18390192833814450996)+η (elt 949509829992146780)*η (elt 6158588192623893190)+η (elt 16986973306688215796)*η (elt 11145544052601001971))+y*(η (elt 3388295610465137521)*η (elt 1420109269641760990)+η (elt 17059476024075683935)*η (elt 12005945367384949897)+η (elt 17379955914906134644)*η (elt 1981125913006896719)+η (elt 949509829992146780)*η (elt 7881385029005910825)+η (elt 16986973306688215796)*η (elt 17454737284002287384))+z*(η (elt 3388295610465137521)*η (elt 515413194736627773)+η (elt 17059476024075683935)*η (elt 14831537734566429823)+η (elt 17379955914906134644)*η (elt 8723272026410266924)+η (elt 949509829992146780)*η (elt 13624262735580370923)+η (elt 16986973306688215796)*η (elt 2818869037069284184))+u*(η (elt 3388295610465137521)*η (elt 4763782818202653922)+η (elt 17059476024075683935)*η (elt 17995450015709424488)+η (elt 17379955914906134644)*η (elt 9019956970791471461)+η (elt 949509829992146780)*η (elt 16964235535127383849)+η (elt 16986973306688215796)*η (elt 16416434377726970570))+v*(η (elt 3388295610465137521)*η (elt 659853487343556307)+η (elt 17059476024075683935)*η (elt 12268719832636386239)+η (elt 17379955914906134644)*η (elt 7540430999259856312)+η (elt 949509829992146780)*η (elt 16091260822429777432)+η (elt 16986973306688215796)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 3388295610465137521) * h0 + η (elt 17059476024075683935) * h1 + η (elt 17379955914906134644) * h2 + η (elt 949509829992146780) * h3 + η (elt 16986973306688215796) * h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:elt 1849573894586277786*elt 12920366921436690840+elt 5761288494007852954*elt 15065229610042406734+elt 9221783232800191215*elt 18390192833814450996+elt 17921086284476473373*elt 6158588192623893190+elt 3309787793070417890*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 1849573894586277786*elt 1420109269641760990+elt 5761288494007852954*elt 12005945367384949897+elt 9221783232800191215*elt 1981125913006896719+elt 17921086284476473373*elt 7881385029005910825+elt 3309787793070417890*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1849573894586277786*elt 515413194736627773+elt 5761288494007852954*elt 14831537734566429823+elt 9221783232800191215*elt 8723272026410266924+elt 17921086284476473373*elt 13624262735580370923+elt 3309787793070417890*elt 2818869037069284184=1:=by decide +kernel
  have e3:elt 1849573894586277786*elt 4763782818202653922+elt 5761288494007852954*elt 17995450015709424488+elt 9221783232800191215*elt 9019956970791471461+elt 17921086284476473373*elt 16964235535127383849+elt 3309787793070417890*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1849573894586277786*elt 659853487343556307+elt 5761288494007852954*elt 12268719832636386239+elt 9221783232800191215*elt 7540430999259856312+elt 17921086284476473373*elt 16091260822429777432+elt 3309787793070417890*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1849573894586277786)*η (elt 12920366921436690840)+η (elt 5761288494007852954)*η (elt 15065229610042406734)+η (elt 9221783232800191215)*η (elt 18390192833814450996)+η (elt 17921086284476473373)*η (elt 6158588192623893190)+η (elt 3309787793070417890)*η (elt 11145544052601001971))+y*(η (elt 1849573894586277786)*η (elt 1420109269641760990)+η (elt 5761288494007852954)*η (elt 12005945367384949897)+η (elt 9221783232800191215)*η (elt 1981125913006896719)+η (elt 17921086284476473373)*η (elt 7881385029005910825)+η (elt 3309787793070417890)*η (elt 17454737284002287384))+z*(η (elt 1849573894586277786)*η (elt 515413194736627773)+η (elt 5761288494007852954)*η (elt 14831537734566429823)+η (elt 9221783232800191215)*η (elt 8723272026410266924)+η (elt 17921086284476473373)*η (elt 13624262735580370923)+η (elt 3309787793070417890)*η (elt 2818869037069284184))+u*(η (elt 1849573894586277786)*η (elt 4763782818202653922)+η (elt 5761288494007852954)*η (elt 17995450015709424488)+η (elt 9221783232800191215)*η (elt 9019956970791471461)+η (elt 17921086284476473373)*η (elt 16964235535127383849)+η (elt 3309787793070417890)*η (elt 16416434377726970570))+v*(η (elt 1849573894586277786)*η (elt 659853487343556307)+η (elt 5761288494007852954)*η (elt 12268719832636386239)+η (elt 9221783232800191215)*η (elt 7540430999259856312)+η (elt 17921086284476473373)*η (elt 16091260822429777432)+η (elt 3309787793070417890)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1849573894586277786) * h0 + η (elt 5761288494007852954) * h1 + η (elt 9221783232800191215) * h2 + η (elt 17921086284476473373) * h3 + η (elt 3309787793070417890) * h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:elt 4625109544540561307*elt 12920366921436690840+elt 6164222054377514808*elt 15065229610042406734+elt 11036355617437878157*elt 18390192833814450996+elt 7950593869985730685*elt 6158588192623893190+elt 17085007435096102255*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 4625109544540561307*elt 1420109269641760990+elt 6164222054377514808*elt 12005945367384949897+elt 11036355617437878157*elt 1981125913006896719+elt 7950593869985730685*elt 7881385029005910825+elt 17085007435096102255*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 4625109544540561307*elt 515413194736627773+elt 6164222054377514808*elt 14831537734566429823+elt 11036355617437878157*elt 8723272026410266924+elt 7950593869985730685*elt 13624262735580370923+elt 17085007435096102255*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 4625109544540561307*elt 4763782818202653922+elt 6164222054377514808*elt 17995450015709424488+elt 11036355617437878157*elt 9019956970791471461+elt 7950593869985730685*elt 16964235535127383849+elt 17085007435096102255*elt 16416434377726970570=1:=by decide +kernel
  have e4:elt 4625109544540561307*elt 659853487343556307+elt 6164222054377514808*elt 12268719832636386239+elt 11036355617437878157*elt 7540430999259856312+elt 7950593869985730685*elt 16091260822429777432+elt 17085007435096102255*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 4625109544540561307)*η (elt 12920366921436690840)+η (elt 6164222054377514808)*η (elt 15065229610042406734)+η (elt 11036355617437878157)*η (elt 18390192833814450996)+η (elt 7950593869985730685)*η (elt 6158588192623893190)+η (elt 17085007435096102255)*η (elt 11145544052601001971))+y*(η (elt 4625109544540561307)*η (elt 1420109269641760990)+η (elt 6164222054377514808)*η (elt 12005945367384949897)+η (elt 11036355617437878157)*η (elt 1981125913006896719)+η (elt 7950593869985730685)*η (elt 7881385029005910825)+η (elt 17085007435096102255)*η (elt 17454737284002287384))+z*(η (elt 4625109544540561307)*η (elt 515413194736627773)+η (elt 6164222054377514808)*η (elt 14831537734566429823)+η (elt 11036355617437878157)*η (elt 8723272026410266924)+η (elt 7950593869985730685)*η (elt 13624262735580370923)+η (elt 17085007435096102255)*η (elt 2818869037069284184))+u*(η (elt 4625109544540561307)*η (elt 4763782818202653922)+η (elt 6164222054377514808)*η (elt 17995450015709424488)+η (elt 11036355617437878157)*η (elt 9019956970791471461)+η (elt 7950593869985730685)*η (elt 16964235535127383849)+η (elt 17085007435096102255)*η (elt 16416434377726970570))+v*(η (elt 4625109544540561307)*η (elt 659853487343556307)+η (elt 6164222054377514808)*η (elt 12268719832636386239)+η (elt 11036355617437878157)*η (elt 7540430999259856312)+η (elt 7950593869985730685)*η (elt 16091260822429777432)+η (elt 17085007435096102255)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 4625109544540561307) * h0 + η (elt 6164222054377514808) * h1 + η (elt 11036355617437878157) * h2 + η (elt 7950593869985730685) * h3 + η (elt 17085007435096102255) * h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:elt 16304860095463546133*elt 12920366921436690840+elt 8347829123372175612*elt 15065229610042406734+elt 5257671627417223303*elt 18390192833814450996+elt 16259354835231556107*elt 6158588192623893190+elt 4352429020051104724*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 16304860095463546133*elt 1420109269641760990+elt 8347829123372175612*elt 12005945367384949897+elt 5257671627417223303*elt 1981125913006896719+elt 16259354835231556107*elt 7881385029005910825+elt 4352429020051104724*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 16304860095463546133*elt 515413194736627773+elt 8347829123372175612*elt 14831537734566429823+elt 5257671627417223303*elt 8723272026410266924+elt 16259354835231556107*elt 13624262735580370923+elt 4352429020051104724*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 16304860095463546133*elt 4763782818202653922+elt 8347829123372175612*elt 17995450015709424488+elt 5257671627417223303*elt 9019956970791471461+elt 16259354835231556107*elt 16964235535127383849+elt 4352429020051104724*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 16304860095463546133*elt 659853487343556307+elt 8347829123372175612*elt 12268719832636386239+elt 5257671627417223303*elt 7540430999259856312+elt 16259354835231556107*elt 16091260822429777432+elt 4352429020051104724*elt 17028981701210342382=1:=by decide +kernel
  have g:x*(η (elt 16304860095463546133)*η (elt 12920366921436690840)+η (elt 8347829123372175612)*η (elt 15065229610042406734)+η (elt 5257671627417223303)*η (elt 18390192833814450996)+η (elt 16259354835231556107)*η (elt 6158588192623893190)+η (elt 4352429020051104724)*η (elt 11145544052601001971))+y*(η (elt 16304860095463546133)*η (elt 1420109269641760990)+η (elt 8347829123372175612)*η (elt 12005945367384949897)+η (elt 5257671627417223303)*η (elt 1981125913006896719)+η (elt 16259354835231556107)*η (elt 7881385029005910825)+η (elt 4352429020051104724)*η (elt 17454737284002287384))+z*(η (elt 16304860095463546133)*η (elt 515413194736627773)+η (elt 8347829123372175612)*η (elt 14831537734566429823)+η (elt 5257671627417223303)*η (elt 8723272026410266924)+η (elt 16259354835231556107)*η (elt 13624262735580370923)+η (elt 4352429020051104724)*η (elt 2818869037069284184))+u*(η (elt 16304860095463546133)*η (elt 4763782818202653922)+η (elt 8347829123372175612)*η (elt 17995450015709424488)+η (elt 5257671627417223303)*η (elt 9019956970791471461)+η (elt 16259354835231556107)*η (elt 16964235535127383849)+η (elt 4352429020051104724)*η (elt 16416434377726970570))+v*(η (elt 16304860095463546133)*η (elt 659853487343556307)+η (elt 8347829123372175612)*η (elt 12268719832636386239)+η (elt 5257671627417223303)*η (elt 7540430999259856312)+η (elt 16259354835231556107)*η (elt 16091260822429777432)+η (elt 4352429020051104724)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 16304860095463546133) * h0 + η (elt 8347829123372175612) * h1 + η (elt 5257671627417223303) * h2 + η (elt 16259354835231556107) * h3 + η (elt 4352429020051104724) * h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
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
private theorem stepBit {p:F[X]} (hp:Sparse p) {n:ℕ} (h:p.coeff n≠0):
  ∃i j:ℕ,unitBit i /\ (j=0\/i=0) /\ n=128*j+i:=by
 by_cases nx:n<128
 .exact ⟨n,0,by have:=bits hp h nx;unfold unitBit;omega,Or.inl rfl,by omega⟩
 obtain ⟨i,rfl⟩:=hp n (by omega) h
 have a:7<= i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt nx)
 obtain ⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a
 exact ⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
theorem stepTop {a b:F[X]} {n:ℕ} (h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i<=a.natDegree /\ n=128*j+i:=by
 obtain ⟨i,k,e,hi,hk⟩:=factor h
 obtain ⟨j,hj,_⟩:=uiL b 7 k hk
 norm_num at hj
 exact ⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private theorem radix1 {p:F[X]} (hp:Sparse p) {k:ℕ} (nz:(p).coeff k≠0):
  ∃p j:ℕ,unitBit p/\(j=0\/p=0)/\k=128*j+p:=by
 exact stepBit hp nz
private theorem radix2 {p q:F[X]} (hp:Sparse p) (hq:Sparse q) {k:ℕ} (nz:(p*q).coeff k≠0):
  ∃p q j:ℕ,unitBit p/\unitBit q/\(j=0\/p=0\/q=0)/\k=128*j+p+q:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,j,p₁,z₁,ej⟩:=radix1 hp hx
 obtain ⟨q₀,d,q₁,z₂,ed⟩:=stepBit hq hy
 exact ⟨p₀,q₀,j+d,p₁,q₁,by omega,by omega⟩
private theorem radix3 {p q r:F[X]} (hp:Sparse p) (hq:Sparse q) (hr:Sparse r) {k:ℕ} (nz:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,unitBit p/\unitBit q/\unitBit r/\(j=0\/p=0\/q=0\/r=0)/\k=128*j+p+q+r:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,q₀,j,p₁,q₁,z₁,ej⟩:=radix2 hp hq hx
 obtain ⟨r₀,d,r₁,z₂,ed⟩:=stepBit hr hy
 exact ⟨p₀,q₀,r₀,j+d,p₁,q₁,r₁,by omega,by omega⟩
def Digit (i:ℕ):Prop:= i=112\/i=104\/i=88\/i=100\/i=84
theorem dead2 {a p q:F[X]} (ha:a.natDegree<=3) (hp:Sparse p) (hq:Sparse q)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:Digit i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=stepTop hx
 obtain ⟨v,w,d,hv,hw,_,ey⟩:=radix2 hp hq hy
 unfold unitBit at hv hw
 unfold Digit at di
 have hit:j+d=m:=by omega
 omega
theorem dead1 {a p:F[X]} (ha:a.natDegree<=4) (hp:Sparse p)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:Digit i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=stepTop hx
 obtain ⟨v,d,hv,_,ey⟩:=stepBit hp hy
 unfold unitBit at hv
 unfold Digit at di
 omega
private theorem arithmetic (x y z d u j n m i:ℕ)
 (hx:unitBit x) (hy:unitBit y) (hz:unitBit z) (rest:d=0\/x=0\/y=0\/z=0)
 (di:Digit i) (hu:u<=3) (cn:n<=3) (le:128*j+u<=n+128*m)
 (eq:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m/\128*d+x+y+z=i:=by
 unfold unitBit at hx hy hz
 unfold Digit at di
 have x1:x<=64:=by clear * - hx;omega
 have y1:y<=64:=by clear * - hy;omega
 have z1:z<=64:=by clear * - hz;omega
 have hit:j+d=m:=by omega
 have top:x+y+z=i:=by
  rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 have hd:d=0:=by
  rcases rest with h|h|h|h
  .exact h
  all_goals rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
theorem uAE2 {a p q r:F[X]} (ha:a.natDegree<=3) (hp:Sparse p) (hq:Sparse q) (hr:Sparse r)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:Digit i)
  (le:(a*b^128).natDegree<=n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 .rintro ⟨x,y⟩ mem outside
  have eq:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra nz
  have hx:(a*b^128).coeff x≠0:=left_ne_zero_of_mul nz
  obtain ⟨u,j,hu,ex⟩:=stepTop hx
  obtain ⟨x0,y0,z0,d,vx,vy,vz,rest,ey⟩:=radix3 hp hq hr (right_ne_zero_of_mul nz:(p*q*r).coeff y≠0)
  have hle: x<=n+128*m:=(le_natDegree_of_ne_zero hx).trans le
  apply outside
  rw[Prod.mk.injEq,ex,ey]
  exact arithmetic _ _ _ _ _ _ _ _ _ vx vy vz rest di (hu.trans ha) cn (ex ▸ hle) (by rw[<-ex,<-ey];exact eq)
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
theorem uCEY (eq:obstruction a b c d f g h y l):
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
 linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) eq
theorem read65
 (ha:a.natDegree<=3)
 (hb:b.natDegree<=3)
 (hc:c.natDegree<=3)
 (hd:d.natDegree<=3)
 (hf:f.natDegree<=3)
 (hg:g.natDegree<=4) (sh:Sparse h) (sy:Sparse y) (sl:Sparse l)
 (eq:obstruction a b c d f g h y l)
 (m n i:ℕ) (cn:n<=3) (di:Digit i)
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
 have ll4:Sparse (l^4):=sl.twist 2
 have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (uCEY eq)
 simp only[coeff_add,
  coeff_zero,
  uAE2 ha sh yy ll4 (a^2) m n i cn di l0,
  uAE2 ha sh yy ll (b^2) m n i cn di l1,
  uAE2 hb sh sy ll4 (a^2) m n i cn di l2,
  uAE2 hb sh sy ll (b^2) m n i cn di l3,
  uAE2 hb sh sl ll (a*f+b*d) m n i cn di l4,
  dead2 ha sh yy (c^2) m n i cn di,
  dead2 hd yy ll4 (a^2) m n i cn di,
  dead2 hd yy ll (b^2) m n i cn di,
  dead2 hd yy one (c^2) m n i cn di,
  dead2 hb sh sy (c^2) m n i cn di,
  dead2 hf sy ll4 (a^2) m n i cn di,
  dead2 hf sy ll (b^2) m n i cn di,
  dead2 hf sy one (c^2) m n i cn di,
  dead2 hc sh ll4 (a^2) m n i cn di,
  dead2 hc sh ll (b^2) m n i cn di,
  dead2 hc sh one (c^2) m n i cn di,
  dead1 hg ll4 (a^2) m n i cn di,
  dead1 hg ll (b^2) m n i cn di,
  dead1 hg one (c^2) m n i cn di,
  dead2 ha sh ll4 (d^2) m n i cn di,
  dead2 ha sh ll (f^2) m n i cn di,
  dead2 ha sh one (g^2) m n i cn di,
  dead2 hd ll4 one (d^2) m n i cn di,
  dead2 hd ll one (f^2) m n i cn di,
  dead2 hd one one (g^2) m n i cn di,
  dead2 hb sh ll4 (a*d) m n i cn di,
  dead2 hb sh ll (a*g) m n i cn di,
  dead2 hb sh ll (b*f) m n i cn di,
  dead2 hb sh sl (b*g) m n i cn di,
  dead2 hb sh ll (c*d) m n i cn di,
  dead2 hb sh sl (c*f) m n i cn di,
  dead2 hb sh one (c*g) m n i cn di,
  dead2 hf ll4 one (a*d) m n i cn di,
  dead2 hf ll one (a*g) m n i cn di,
  dead2 hf ll one (b*f) m n i cn di,
  dead2 hf sl one (b*g) m n i cn di,
  dead2 hf ll one (c*d) m n i cn di,
  dead2 hf sl one (c*f) m n i cn di,
  dead2 hf one one (c*g) m n i cn di,
  dead2 hf sl ll (a*f+b*d) m n i cn di,add_zero] at g0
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
    ∃ m n:ℕ,n<=3 /\ (a*b^128).natDegree=n+128*m:=by
 by_cases hz:a*b^128=0
 .exact ⟨0,0,by decide, by simp [hz]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp hz
 exact ⟨b.natDegree,a.natDegree,ha,by rw[natDegree_mul ax bx,natDegree_pow]⟩
theorem uDHC (η:BF64 →+* F) {a b c d f g:F[X]}
 (ha:a.natDegree<=3) (hb:b.natDegree<=3) (hc:c.natDegree<=3)
 (hd:d.natDegree<=3) (hf:f.natDegree<=3) (hg:g.natDegree<=4) (nz:a≠0\/b≠0)
 (eq:obstruction a b c d f g (linear η top52) (linear η base52) (linear η low5)): False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne
 obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have cap:∀ p∈S,p.natDegree<=w.natDegree:=by
  intro p h
  by_cases z:p=0
  .simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only [S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n<=3 /\ w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  .exact shape ha _
  .exact shape ha _
  .exact shape hb _
  .exact shape hb _
  .exact shape hb _
 rw[en] at cap
 have row := fun i (hi:Digit i) => read65 ha hb hc hd hf hg (ueW η top52)
  (ueW η base52) (ueW η low5) eq m n i cn hi
  (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S]))
 obtain ⟨p00,p01,p02,p03,p04⟩:=tile0 η
 obtain ⟨p10,p11,p12,p13,p14⟩:=tile1 η
 obtain ⟨p20,p21,p22,p23,p24⟩:=tile2 η
 obtain ⟨p30,p31,p32,p33,p34⟩:=tile3 η
 obtain ⟨p40,p41,p42,p43,p44⟩:=tile4 η
 have q0:=row 112 (by unfold Digit;decide)
 rw[p00,p10,p20,p30,p40] at q0
 have q1:=row 104 (by unfold Digit;decide)
 rw[p01,p11,p21,p31,p41] at q1
 have q2:=row 88 (by unfold Digit;decide)
 rw[p02,p12,p22,p32,p42] at q2
 have q3:=row 100 (by unfold Digit;decide)
 rw[p03,p13,p23,p33,p43] at q3
 have q4:=row 84 (by unfold Digit;decide)
 rw[p04,p14,p24,p34,p44] at q4
 obtain ⟨z0,z1,z2,z3,z4⟩:=uDKu η _ _ _ _ _ q0 q1 q2 q3 q4
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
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
private theorem uAXK {x y a r:F[X]} (cp:IsCoprime y x)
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
private theorem uArs {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree)
 (da:a.natDegree<=1200) (db:b.natDegree<=1200) (dc:c.natDegree<=1200)
 (dd:d.natDegree<=1200) (df:f.natDegree<=1200)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=uAXK (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=uAXK (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=uAXK (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=uAXK (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
theorem uDc9 {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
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
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree<=1200:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree<=1200:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree<=1200:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree<=1200:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree<=1200:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0:=by
  rcases lt_max_iff.mp top with u|u
  .obtain ⟨z4,z3,z2,z1,z0⟩:=uArs cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uArs cp u h0 h1 h2 h3 h4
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

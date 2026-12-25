import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem tile0 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 112=η (elt 12920366921436690840) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 104=η (elt 15065229610042406734) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 88=η (elt 18390192833814450996) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 100=η (elt 6158588192623893190) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 84=η (elt 11145544052601001971):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile1 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 112=η (elt 1420109269641760990) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 104=η (elt 12005945367384949897) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 88=η (elt 1981125913006896719) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 100=η (elt 7881385029005910825) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 84=η (elt 17454737284002287384):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile2 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 112=η (elt 515413194736627773) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 104=η (elt 14831537734566429823) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 88=η (elt 8723272026410266924) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 100=η (elt 13624262735580370923) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 84=η (elt 2818869037069284184):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact coeff_linear η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact coeff_linear η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact coeff_linear η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact coeff_linear η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact coeff_linear η base52 6
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile3 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 112=η (elt 4763782818202653922) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 104=η (elt 17995450015709424488) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 88=η (elt 9019956970791471461) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 100=η (elt 16964235535127383849) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 84=η (elt 16416434377726970570):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact coeff_linear η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact coeff_linear η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact coeff_linear η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact coeff_linear η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact coeff_linear η base52 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile4 (η:BF64 →+* F):
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 112=η (elt 659853487343556307) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 104=η (elt 12268719832636386239) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 88=η (elt 7540430999259856312) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 100=η (elt 16091260822429777432) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 84=η (elt 17028981701210342382):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2low5pow0 : ((linear η low5)).coeff 4=η ((atIndex low5 2)):=by
  exact coeff_linear η low5 2
 have h3low5pow0 : ((linear η low5)).coeff 8=η ((atIndex low5 3)):=by
  exact coeff_linear η low5 3
 have h4low5pow0 : ((linear η low5)).coeff 16=η ((atIndex low5 4)):=by
  exact coeff_linear η low5 4
 have h5low5pow0 : ((linear η low5)).coeff 32=η ((atIndex low5 5)):=by
  exact coeff_linear η low5 5
 have h6low5pow0 : ((linear η low5)).coeff 64=η ((atIndex low5 6)):=by
  exact coeff_linear η low5 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4low5pow0,h5low5pow0,h6low5pow0,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3low5pow0,h5low5pow0,h6low5pow0,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3low5pow0,h4low5pow0,h6low5pow0,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2low5pow0,h5low5pow0,h6low5pow0,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2low5pow0,h4low5pow0,h6low5pow0,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem separate65 (η:BF64 →+* F) (x y z u v:F)
 (h0:x*η (elt 12920366921436690840)+y*η (elt 1420109269641760990)+z*η (elt 515413194736627773)+u*η (elt 4763782818202653922)+v*η (elt 659853487343556307)=0)
 (h1:x*η (elt 15065229610042406734)+y*η (elt 12005945367384949897)+z*η (elt 14831537734566429823)+u*η (elt 17995450015709424488)+v*η (elt 12268719832636386239)=0)
 (h2:x*η (elt 18390192833814450996)+y*η (elt 1981125913006896719)+z*η (elt 8723272026410266924)+u*η (elt 9019956970791471461)+v*η (elt 7540430999259856312)=0)
 (h3:x*η (elt 6158588192623893190)+y*η (elt 7881385029005910825)+z*η (elt 13624262735580370923)+u*η (elt 16964235535127383849)+v*η (elt 16091260822429777432)=0)
 (h4:x*η (elt 11145544052601001971)+y*η (elt 17454737284002287384)+z*η (elt 2818869037069284184)+u*η (elt 16416434377726970570)+v*η (elt 17028981701210342382)=0)
 :x=0∧y=0∧z=0∧u=0∧v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have e0:elt 1554965133710735943*elt 12920366921436690840+elt 8458861944540081488*elt 15065229610042406734+elt 5881402136204488136*elt 18390192833814450996+elt 17571410316902375841*elt 6158588192623893190+elt 6945848019918712185*elt 11145544052601001971=1:=by decide +kernel
  have e1:elt 1554965133710735943*elt 1420109269641760990+elt 8458861944540081488*elt 12005945367384949897+elt 5881402136204488136*elt 1981125913006896719+elt 17571410316902375841*elt 7881385029005910825+elt 6945848019918712185*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1554965133710735943*elt 515413194736627773+elt 8458861944540081488*elt 14831537734566429823+elt 5881402136204488136*elt 8723272026410266924+elt 17571410316902375841*elt 13624262735580370923+elt 6945848019918712185*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 1554965133710735943*elt 4763782818202653922+elt 8458861944540081488*elt 17995450015709424488+elt 5881402136204488136*elt 9019956970791471461+elt 17571410316902375841*elt 16964235535127383849+elt 6945848019918712185*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1554965133710735943*elt 659853487343556307+elt 8458861944540081488*elt 12268719832636386239+elt 5881402136204488136*elt 7540430999259856312+elt 17571410316902375841*elt 16091260822429777432+elt 6945848019918712185*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1554965133710735943)*η (elt 12920366921436690840)+η (elt 8458861944540081488)*η (elt 15065229610042406734)+η (elt 5881402136204488136)*η (elt 18390192833814450996)+η (elt 17571410316902375841)*η (elt 6158588192623893190)+η (elt 6945848019918712185)*η (elt 11145544052601001971))+y*(η (elt 1554965133710735943)*η (elt 1420109269641760990)+η (elt 8458861944540081488)*η (elt 12005945367384949897)+η (elt 5881402136204488136)*η (elt 1981125913006896719)+η (elt 17571410316902375841)*η (elt 7881385029005910825)+η (elt 6945848019918712185)*η (elt 17454737284002287384))+z*(η (elt 1554965133710735943)*η (elt 515413194736627773)+η (elt 8458861944540081488)*η (elt 14831537734566429823)+η (elt 5881402136204488136)*η (elt 8723272026410266924)+η (elt 17571410316902375841)*η (elt 13624262735580370923)+η (elt 6945848019918712185)*η (elt 2818869037069284184))+u*(η (elt 1554965133710735943)*η (elt 4763782818202653922)+η (elt 8458861944540081488)*η (elt 17995450015709424488)+η (elt 5881402136204488136)*η (elt 9019956970791471461)+η (elt 17571410316902375841)*η (elt 16964235535127383849)+η (elt 6945848019918712185)*η (elt 16416434377726970570))+v*(η (elt 1554965133710735943)*η (elt 659853487343556307)+η (elt 8458861944540081488)*η (elt 12268719832636386239)+η (elt 5881402136204488136)*η (elt 7540430999259856312)+η (elt 17571410316902375841)*η (elt 16091260822429777432)+η (elt 6945848019918712185)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1554965133710735943) * h0 + η (elt 8458861944540081488) * h1 + η (elt 5881402136204488136) * h2 + η (elt 17571410316902375841) * h3 + η (elt 6945848019918712185) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 3388295610465137521*elt 12920366921436690840+elt 17059476024075683935*elt 15065229610042406734+elt 17379955914906134644*elt 18390192833814450996+elt 949509829992146780*elt 6158588192623893190+elt 16986973306688215796*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 3388295610465137521*elt 1420109269641760990+elt 17059476024075683935*elt 12005945367384949897+elt 17379955914906134644*elt 1981125913006896719+elt 949509829992146780*elt 7881385029005910825+elt 16986973306688215796*elt 17454737284002287384=1:=by decide +kernel
  have e2:elt 3388295610465137521*elt 515413194736627773+elt 17059476024075683935*elt 14831537734566429823+elt 17379955914906134644*elt 8723272026410266924+elt 949509829992146780*elt 13624262735580370923+elt 16986973306688215796*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 3388295610465137521*elt 4763782818202653922+elt 17059476024075683935*elt 17995450015709424488+elt 17379955914906134644*elt 9019956970791471461+elt 949509829992146780*elt 16964235535127383849+elt 16986973306688215796*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 3388295610465137521*elt 659853487343556307+elt 17059476024075683935*elt 12268719832636386239+elt 17379955914906134644*elt 7540430999259856312+elt 949509829992146780*elt 16091260822429777432+elt 16986973306688215796*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 3388295610465137521)*η (elt 12920366921436690840)+η (elt 17059476024075683935)*η (elt 15065229610042406734)+η (elt 17379955914906134644)*η (elt 18390192833814450996)+η (elt 949509829992146780)*η (elt 6158588192623893190)+η (elt 16986973306688215796)*η (elt 11145544052601001971))+y*(η (elt 3388295610465137521)*η (elt 1420109269641760990)+η (elt 17059476024075683935)*η (elt 12005945367384949897)+η (elt 17379955914906134644)*η (elt 1981125913006896719)+η (elt 949509829992146780)*η (elt 7881385029005910825)+η (elt 16986973306688215796)*η (elt 17454737284002287384))+z*(η (elt 3388295610465137521)*η (elt 515413194736627773)+η (elt 17059476024075683935)*η (elt 14831537734566429823)+η (elt 17379955914906134644)*η (elt 8723272026410266924)+η (elt 949509829992146780)*η (elt 13624262735580370923)+η (elt 16986973306688215796)*η (elt 2818869037069284184))+u*(η (elt 3388295610465137521)*η (elt 4763782818202653922)+η (elt 17059476024075683935)*η (elt 17995450015709424488)+η (elt 17379955914906134644)*η (elt 9019956970791471461)+η (elt 949509829992146780)*η (elt 16964235535127383849)+η (elt 16986973306688215796)*η (elt 16416434377726970570))+v*(η (elt 3388295610465137521)*η (elt 659853487343556307)+η (elt 17059476024075683935)*η (elt 12268719832636386239)+η (elt 17379955914906134644)*η (elt 7540430999259856312)+η (elt 949509829992146780)*η (elt 16091260822429777432)+η (elt 16986973306688215796)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 3388295610465137521) * h0 + η (elt 17059476024075683935) * h1 + η (elt 17379955914906134644) * h2 + η (elt 949509829992146780) * h3 + η (elt 16986973306688215796) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 1849573894586277786*elt 12920366921436690840+elt 5761288494007852954*elt 15065229610042406734+elt 9221783232800191215*elt 18390192833814450996+elt 17921086284476473373*elt 6158588192623893190+elt 3309787793070417890*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 1849573894586277786*elt 1420109269641760990+elt 5761288494007852954*elt 12005945367384949897+elt 9221783232800191215*elt 1981125913006896719+elt 17921086284476473373*elt 7881385029005910825+elt 3309787793070417890*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1849573894586277786*elt 515413194736627773+elt 5761288494007852954*elt 14831537734566429823+elt 9221783232800191215*elt 8723272026410266924+elt 17921086284476473373*elt 13624262735580370923+elt 3309787793070417890*elt 2818869037069284184=1:=by decide +kernel
  have e3:elt 1849573894586277786*elt 4763782818202653922+elt 5761288494007852954*elt 17995450015709424488+elt 9221783232800191215*elt 9019956970791471461+elt 17921086284476473373*elt 16964235535127383849+elt 3309787793070417890*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1849573894586277786*elt 659853487343556307+elt 5761288494007852954*elt 12268719832636386239+elt 9221783232800191215*elt 7540430999259856312+elt 17921086284476473373*elt 16091260822429777432+elt 3309787793070417890*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1849573894586277786)*η (elt 12920366921436690840)+η (elt 5761288494007852954)*η (elt 15065229610042406734)+η (elt 9221783232800191215)*η (elt 18390192833814450996)+η (elt 17921086284476473373)*η (elt 6158588192623893190)+η (elt 3309787793070417890)*η (elt 11145544052601001971))+y*(η (elt 1849573894586277786)*η (elt 1420109269641760990)+η (elt 5761288494007852954)*η (elt 12005945367384949897)+η (elt 9221783232800191215)*η (elt 1981125913006896719)+η (elt 17921086284476473373)*η (elt 7881385029005910825)+η (elt 3309787793070417890)*η (elt 17454737284002287384))+z*(η (elt 1849573894586277786)*η (elt 515413194736627773)+η (elt 5761288494007852954)*η (elt 14831537734566429823)+η (elt 9221783232800191215)*η (elt 8723272026410266924)+η (elt 17921086284476473373)*η (elt 13624262735580370923)+η (elt 3309787793070417890)*η (elt 2818869037069284184))+u*(η (elt 1849573894586277786)*η (elt 4763782818202653922)+η (elt 5761288494007852954)*η (elt 17995450015709424488)+η (elt 9221783232800191215)*η (elt 9019956970791471461)+η (elt 17921086284476473373)*η (elt 16964235535127383849)+η (elt 3309787793070417890)*η (elt 16416434377726970570))+v*(η (elt 1849573894586277786)*η (elt 659853487343556307)+η (elt 5761288494007852954)*η (elt 12268719832636386239)+η (elt 9221783232800191215)*η (elt 7540430999259856312)+η (elt 17921086284476473373)*η (elt 16091260822429777432)+η (elt 3309787793070417890)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1849573894586277786) * h0 + η (elt 5761288494007852954) * h1 + η (elt 9221783232800191215) * h2 + η (elt 17921086284476473373) * h3 + η (elt 3309787793070417890) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 4625109544540561307*elt 12920366921436690840+elt 6164222054377514808*elt 15065229610042406734+elt 11036355617437878157*elt 18390192833814450996+elt 7950593869985730685*elt 6158588192623893190+elt 17085007435096102255*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 4625109544540561307*elt 1420109269641760990+elt 6164222054377514808*elt 12005945367384949897+elt 11036355617437878157*elt 1981125913006896719+elt 7950593869985730685*elt 7881385029005910825+elt 17085007435096102255*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 4625109544540561307*elt 515413194736627773+elt 6164222054377514808*elt 14831537734566429823+elt 11036355617437878157*elt 8723272026410266924+elt 7950593869985730685*elt 13624262735580370923+elt 17085007435096102255*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 4625109544540561307*elt 4763782818202653922+elt 6164222054377514808*elt 17995450015709424488+elt 11036355617437878157*elt 9019956970791471461+elt 7950593869985730685*elt 16964235535127383849+elt 17085007435096102255*elt 16416434377726970570=1:=by decide +kernel
  have e4:elt 4625109544540561307*elt 659853487343556307+elt 6164222054377514808*elt 12268719832636386239+elt 11036355617437878157*elt 7540430999259856312+elt 7950593869985730685*elt 16091260822429777432+elt 17085007435096102255*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 4625109544540561307)*η (elt 12920366921436690840)+η (elt 6164222054377514808)*η (elt 15065229610042406734)+η (elt 11036355617437878157)*η (elt 18390192833814450996)+η (elt 7950593869985730685)*η (elt 6158588192623893190)+η (elt 17085007435096102255)*η (elt 11145544052601001971))+y*(η (elt 4625109544540561307)*η (elt 1420109269641760990)+η (elt 6164222054377514808)*η (elt 12005945367384949897)+η (elt 11036355617437878157)*η (elt 1981125913006896719)+η (elt 7950593869985730685)*η (elt 7881385029005910825)+η (elt 17085007435096102255)*η (elt 17454737284002287384))+z*(η (elt 4625109544540561307)*η (elt 515413194736627773)+η (elt 6164222054377514808)*η (elt 14831537734566429823)+η (elt 11036355617437878157)*η (elt 8723272026410266924)+η (elt 7950593869985730685)*η (elt 13624262735580370923)+η (elt 17085007435096102255)*η (elt 2818869037069284184))+u*(η (elt 4625109544540561307)*η (elt 4763782818202653922)+η (elt 6164222054377514808)*η (elt 17995450015709424488)+η (elt 11036355617437878157)*η (elt 9019956970791471461)+η (elt 7950593869985730685)*η (elt 16964235535127383849)+η (elt 17085007435096102255)*η (elt 16416434377726970570))+v*(η (elt 4625109544540561307)*η (elt 659853487343556307)+η (elt 6164222054377514808)*η (elt 12268719832636386239)+η (elt 11036355617437878157)*η (elt 7540430999259856312)+η (elt 7950593869985730685)*η (elt 16091260822429777432)+η (elt 17085007435096102255)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 4625109544540561307) * h0 + η (elt 6164222054377514808) * h1 + η (elt 11036355617437878157) * h2 + η (elt 7950593869985730685) * h3 + η (elt 17085007435096102255) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 16304860095463546133*elt 12920366921436690840+elt 8347829123372175612*elt 15065229610042406734+elt 5257671627417223303*elt 18390192833814450996+elt 16259354835231556107*elt 6158588192623893190+elt 4352429020051104724*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 16304860095463546133*elt 1420109269641760990+elt 8347829123372175612*elt 12005945367384949897+elt 5257671627417223303*elt 1981125913006896719+elt 16259354835231556107*elt 7881385029005910825+elt 4352429020051104724*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 16304860095463546133*elt 515413194736627773+elt 8347829123372175612*elt 14831537734566429823+elt 5257671627417223303*elt 8723272026410266924+elt 16259354835231556107*elt 13624262735580370923+elt 4352429020051104724*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 16304860095463546133*elt 4763782818202653922+elt 8347829123372175612*elt 17995450015709424488+elt 5257671627417223303*elt 9019956970791471461+elt 16259354835231556107*elt 16964235535127383849+elt 4352429020051104724*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 16304860095463546133*elt 659853487343556307+elt 8347829123372175612*elt 12268719832636386239+elt 5257671627417223303*elt 7540430999259856312+elt 16259354835231556107*elt 16091260822429777432+elt 4352429020051104724*elt 17028981701210342382=1:=by decide +kernel
  have g:x*(η (elt 16304860095463546133)*η (elt 12920366921436690840)+η (elt 8347829123372175612)*η (elt 15065229610042406734)+η (elt 5257671627417223303)*η (elt 18390192833814450996)+η (elt 16259354835231556107)*η (elt 6158588192623893190)+η (elt 4352429020051104724)*η (elt 11145544052601001971))+y*(η (elt 16304860095463546133)*η (elt 1420109269641760990)+η (elt 8347829123372175612)*η (elt 12005945367384949897)+η (elt 5257671627417223303)*η (elt 1981125913006896719)+η (elt 16259354835231556107)*η (elt 7881385029005910825)+η (elt 4352429020051104724)*η (elt 17454737284002287384))+z*(η (elt 16304860095463546133)*η (elt 515413194736627773)+η (elt 8347829123372175612)*η (elt 14831537734566429823)+η (elt 5257671627417223303)*η (elt 8723272026410266924)+η (elt 16259354835231556107)*η (elt 13624262735580370923)+η (elt 4352429020051104724)*η (elt 2818869037069284184))+u*(η (elt 16304860095463546133)*η (elt 4763782818202653922)+η (elt 8347829123372175612)*η (elt 17995450015709424488)+η (elt 5257671627417223303)*η (elt 9019956970791471461)+η (elt 16259354835231556107)*η (elt 16964235535127383849)+η (elt 4352429020051104724)*η (elt 16416434377726970570))+v*(η (elt 16304860095463546133)*η (elt 659853487343556307)+η (elt 8347829123372175612)*η (elt 12268719832636386239)+η (elt 5257671627417223303)*η (elt 7540430999259856312)+η (elt 16259354835231556107)*η (elt 16091260822429777432)+η (elt 4352429020051104724)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 16304860095463546133) * h0 + η (elt 8347829123372175612) * h1 + η (elt 5257671627417223303) * h2 + η (elt 16259354835231556107) * h3 + η (elt 4352429020051104724) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65

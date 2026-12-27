import ProximityPrize.SubmissionBinaryLower.ProbeLayer72
import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open B6444Field Pole53
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def inv6 : List BF64:=[elt 5234313607304865334,elt 4682110348290962813,elt 12421885778444906359,
  elt 5198422475941132478,elt 1552875386710717153]
def alpha6 : List BF64:=[elt 7018698186103860356,elt 1003383547435114701,elt 13520085243339112958,
  elt 15663889868357789165,elt 17466465219561305688]
theorem checkLow72 : (mix (low6.take 5) inv6).take 5 = [1,0,0,0,0] :=by decide +kernel
theorem checkHigh72 : (mix (high6.take 5) inv6).take 5 = alpha6 :=by decide +kernel
theorem checkDet72 : atIndex alpha6 3 * atIndex alpha6 3 ^ 2 ≠
   atIndex alpha6 4 * atIndex alpha6 2 ^ 2 :=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem atZero72 (ι:BF64 →+* R) (xs:List BF64) : leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem trunc72 (ι:BF64 →+* R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,atZero72,atZero72]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[←pow_mul,←pow_succ'])]
theorem nil72 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[←pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem change72 (ι:BF64 →+* R) (y:R) (nil:y^32=0):
 leval ι low6 (leval ι inv6 y)=y ∧
 leval ι high6 (leval ι inv6 y)=leval ι alpha6 y:=by
 have step (s:List BF64):leval ι s (leval ι inv6 y)=leval ι ((mix (s.take 5) inv6).take 5) y:=by
  rw[trunc72 ι s 5 _ (nil72 ι _ _ nil),←mix_val]
  exact trunc72 _ _ _ _ nil
 rw[step,step high6,checkLow72,checkHigh72]
 simp [leval]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72

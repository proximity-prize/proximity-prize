import ProximityPrize.SubmissionBinaryLower.ProbeLayer72
import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def kUg:List BF64:=[elt 0x48a4047e46666636,elt 0x40fa328e0d10357d,elt 0xac63674d30af6f77,
 elt 0x482481b30ee0b8be,elt 0x158cebefcd56f2e1]
def kUb:List BF64:=[elt 0x61676cd048662c84,elt 0xdecbc052e5760cd,elt 0xbba0fde5763a81fe,
 elt 0xd96150d82c4e65ed,elt 0xf26559936daab658]
theorem jeO:(mix (low6.take 5) kUg).take 5=[1,0,0,0,0]:=by decide +kernel
theorem jeQ:(mix (high6.take 5) kUg).take 5=kUb:=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem jeC (ι:BF64 →+* R) (xs:List BF64):leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem kUi (ι:BF64 →+* R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,jeC,jeC]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[←pow_mul,←pow_succ'])]
theorem kUj (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[←pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem kUk (ι:BF64 →+* R) (y:R) (nil:y^32=0):
 leval ι low6 (leval ι kUg y)=y/\
 leval ι high6 (leval ι kUg y)=leval ι kUb y:=by
 have step (s:List BF64):leval ι s (leval ι kUg y)=leval ι ((mix (s.take 5) kUg).take 5) y:=by
  rw[kUi ι s 5 _ (kUj ι _ _ nil),←mix_val]
  exact kUi _ _ _ _ nil
 rw[step,step high6,jeO,jeQ]
 simp [leval]
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB

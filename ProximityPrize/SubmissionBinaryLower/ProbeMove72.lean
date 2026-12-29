import ProximityPrize.SubmissionBinaryLower.ProbeLayer72
import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def inv6 : List BF64:=[elt 5234313607304865334,elt 4682110348290962813,elt 12421885778444906359,
  elt 5198422475941132478,elt 1552875386710717153]
def alpha6 : List BF64:=[elt 7018698186103860356,elt 1003383547435114701,elt 13520085243339112958,
  elt 15663889868357789165,elt 17466465219561305688]
theorem uBct : (mix (low6.take 5) inv6).take 5 = [1,0,0,0,0] :=by decide +kernel
theorem uBcs : (mix (high6.take 5) inv6).take 5 = alpha6 :=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem uApN (ι:BF64 →+* R) (xs:List BF64) : leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem uBPk (ι:BF64 →+* R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,uApN,uApN]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[<-pow_mul,<-pow_succ'])]
theorem nil72 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[<-pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem uArO (ι:BF64 →+* R) (y:R) (nil:y^32=0):
 leval ι low6 (leval ι inv6 y)=y /\
 leval ι high6 (leval ι inv6 y)=leval ι alpha6 y:=by
 have step (s:List BF64):leval ι s (leval ι inv6 y)=leval ι ((mix (s.take 5) inv6).take 5) y:=by
  rw[uBPk ι s 5 _ (nil72 ι _ _ nil),<-mix_val]
  exact uBPk _ _ _ _ nil
 rw[step,step high6,uBct,uBcs]
 simp [leval]
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem move72 (η:BF64 →+* F) (a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η high6) (linear η low6) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η alpha6) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ inv6 y
 have ny:y^32=0:=by
  unfold y
  rw[<-map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,nil72 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  exact (uArO τ _ ny).1
 have hi:ρ (linear η high6)=q (linear η alpha6):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[<-ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact (uArO τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB

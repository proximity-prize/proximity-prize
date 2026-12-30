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
def FR1:List BF64:=[HE 5234313607304865334,HE 4682110348290962813,HE 12421885778444906359,
  HE 5198422475941132478,HE 1552875386710717153]
def Erb:List BF64:=[HE 7018698186103860356,HE 1003383547435114701,HE 13520085243339112958,
  HE 15663889868357789165,HE 17466465219561305688]
theorem RoU:(mix (ABx.take 5) FR1).take 5=[1,0,0,0,0]:=by decide+kernel
theorem RoT:(mix (AAZ.take 5) FR1).take 5=Erb:=by decide+kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem MtY (ι:BF64→+*R) (xs:List BF64):leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem M6k (ι:BF64→+*R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,MtY,MtY]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[<-pow_mul,<-pow_succ'])]
theorem Lp4 (ι:BF64→+*R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[<-pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem MvS (ι:BF64→+*R) (y:R) (nil:y^32=0):
 leval ι ABx (leval ι FR1 y)=y/\
 leval ι AAZ (leval ι FR1 y)=leval ι Erb y:=by
 have step (s:List BF64):leval ι s (leval ι FR1 y)=leval ι ((mix (s.take 5) FR1).take 5) y:=by
  rw[M6k ι s 5 _ (Lp4 ι _ _ nil),<-Iil]
  exact M6k _ _ _ _ nil
 rw[step,step AAZ,RoU,RoT]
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
theorem O2P (η:BF64→+*F) (a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η AAZ) (linear η ABx) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η Erb) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X]→+*A:=Ideal.Quotient.mk I
 let z:F→+*A:=q.comp C
 rw[<-Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ FR1 y
 have ny:y^32=0:=by
  unfold y
  rw[<-map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,Lp4 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η ABx)=q Polynomial.X:=by
  rw[show ρ (linear η ABx)=(linear η ABx).eval₂ z x from rfl,u0T]
  exact (MvS τ _ ny).1
 have hi:ρ (linear η AAZ)=q (linear η Erb):=by
  have ph:eval₂RingHom z y=q:=by ext<;>simp[z,y]
  conv=>rhs;rw[<-ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact (MvS τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB

import ProximityPrize.SubmissionBinaryLower.ProbeLayer72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Fq uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def b7i:List BF64:=[iU 5234313607304865334,iU 4682110348290962813,iU 12421885778444906359,
 iU 5198422475941132478,iU 1552875386710717153]
def aZI:List BF64:=[iU 7018698186103860356,iU 1003383547435114701,iU 13520085243339112958,
 iU 15663889868357789165,iU 17466465219561305688]
lemma loZ:(mix (Ih.take 5) b7i).take 5=[1,0,0,0,0]:=by decide+kernel
lemma loY:(mix (FY.take 5) b7i).take 5=aZI:=by decide+kernel
variable {R:Type} [CommRing R] [CharP R 2]
lemma hEP(ι:BF64 →+* R)(xs:List BF64):leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
lemma fxZ(ι:BF64 →+* R)(xs:List BF64)(n:ℕ)(y:R)(nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only[pow_zero,pow_one] at nil;rw[nil,hEP,hEP]
 | succ n ih=>
  cases xs with
  | nil=>rfl
  | cons c cs=>
   rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[<-pow_mul,<-pow_succ'])]
lemma eLz(ι:BF64 →+* R)(xs:List BF64)(y:R)(nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[<-pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
lemma ei9(ι:BF64 →+* R)(y:R)(nil:y^32=0):
 leval ι Ih (leval ι b7i y)=y /\
 leval ι FY (leval ι b7i y)=leval ι aZI y:=by
 have a (s:List BF64):leval ι s (leval ι b7i y)=leval ι ((mix (s.take 5) b7i).take 5) y:=by
  rw[fxZ ι s 5 _ (eLz ι _ _ nil),<-dDn]
  exact fxZ _ _ _ _ nil
 rw[a,a FY,loZ,loY]
 simp[leval]
end
end ProximityPrize.SubmissionBinaryLower.DE.umB
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Fq uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma i9U(η:BF64 →+* F)(a b:F)(w:Ix->F)
 (e:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η FY) (linear η Ih) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η aZI) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with m|h
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=h
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ b7i y
 have c:y^32=0:=by
  unfold y
  rw[<-map_pow];exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have k:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,eLz _ _ _ c,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have j:ρ (linear η Ih)=q Polynomial.X:=by
  rw[show ρ (linear η Ih)=(linear η Ih).eval₂ z x from rfl,u0T]
  exact(ei9 τ _ c).1
 have f:ρ (linear η FY)=q (linear η aZI):=by
  have l:eval₂RingHom z y=q:=by ext<;>simp[z,y]
  conv=>rhs;rw[<-l]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact(ei9 τ _ c).2
 have d (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain⟨g,hg⟩:=e
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],k,zero_mul] at s
 simpa only[shape,map_sum,map_mul,map_sub,map_pow,j,f,d] using s

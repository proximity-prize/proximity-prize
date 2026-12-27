import ProximityPrize.SubmissionBinaryLower.ProbeChange72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open B6444Field Pole53
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem move72 (η:BF64 →+* F) (a b:F) (w:Ix→F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η high6) (linear η low6) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η alpha6) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ inv6 y
 have ny:y^32=0:=by
  unfold y
  rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,nil72 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,linear_eval]
  exact (change72 τ _ ny).1
 have hi:ρ (linear η high6)=q (linear η alpha6):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,linear_eval]
  exact (change72 τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72

import ProximityPrize.SubmissionBinaryLower.Primitive67
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

theorem reject67 (η:BF64 →+* F)
 {e p a b c d f g:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)=
  e*(linear η rowY*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)+
  (d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply primitive67 (m:=22) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
 ·rw[hd]
  exact nz.imp nn (fun h=>h.imp nn (fun t=>⟨nn t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67

import ProximityPrize.SubmissionLower.TarDiff90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 (L FX atX seedEmbedding liftPoly)
open K1_14_2_4 K1_14_2_4_2
open K1_14_6_1 (Dx Dx_mul rationalJet rationalJet_incl)
open MvPolynomial
variable {n:ℕ} {W:Type*} [Field W] (D:Derivation ℕ W W)
  (ι:FX→+*W) (φ:SourceRing n →+*W)
structure Evaluates : Prop where
  dx : ∀ a, D (ι a)=ι (Dx a)
  coeff : ∀a:FX, φ (MvPolynomial.C a)=ι a
  zero : ∀ j:Fin n, D (φ (MvPolynomial.X (some j)))=0
variable {D ι φ}
private theorem partialX_C (a : FX) : partialX (MvPolynomial.C a : SourceRing n) = MvPolynomial.C (Dx a) := by
  classical
  ext m
  by_cases h : (0 : Option (Fin n) →₀ ℕ) = m <;> simp [coeff_partialX, MvPolynomial.coeff_C, h]
private theorem partialX_mul_X (Q : SourceRing n) (i : Option (Fin n)) :
    partialX (Q * MvPolynomial.X i) = partialX Q * MvPolynomial.X i := by
  classical
  ext m
  simp only [coeff_partialX, coeff_mul_X']
  split <;> simp

theorem Evaluates.step (h:Evaluates D ι φ) (P:SourceRing n) :
    D (φ P)=φ (partialX P) + D (φ ordinate)*φ (separant P) := by
  change D (φ P)=φ (partialX P) + D (φ ordinate)*φ (pderiv none P)
  induction P using MvPolynomial.induction_on with
  | C a => simp [h.coeff,h.dx,partialX_C]
  | add P Q hp hq =>simp only [map_add,hp,hq,mul_add];ring
  | mul_X P i hp =>
    have hi : D (φ (MvPolynomial.X i))=D (φ ordinate)*φ (pderiv none (MvPolynomial.X i)) := by
      cases i with
      | none =>simp [ordinate]
      | some j =>simp [pderiv_X,h.zero]
    simp only [map_mul,D.leibniz,hp,partialX_mul_X,pderiv_mul,map_add,hi,smul_eq_mul]
    ring
theorem Evaluates.motion (h:Evaluates D ι φ) {f:SourceRing n} (hf:φ f=0) (P:SourceRing n) :
    φ (tangent f P)= φ (separant f) * D (φ P) := by
  have e:=h.step f
  rw [hf,map_zero] at e
  rw [h.step,tangent,map_sub,map_mul,map_mul]
  linear_combination φ (separant P) * e

theorem Evaluates.jet (h:Evaluates D ι φ) {f:SourceRing n} (hf:φ f=0) (i:ℕ) :
    φ (cleared f i)=φ (separant f)^(2*i+1)*(D:W→W)^[i+1] (φ ordinate):=by
  induction i with
  | zero =>
    have e:=h.step f
    rw [hf,map_zero] at e
    simp only [cleared,map_neg,Nat.mul_zero,Nat.zero_add,pow_one,Function.iterate_one]
    linear_combination e
  | succ i ih =>
    rw [cleared,map_sub,map_mul,map_mul,map_mul,h.coeff,map_natCast,
      h.motion hf,h.motion hf,ih,Function.iterate_succ_apply' (D:W→W) (i+1)]
    rw [D.leibniz,D.leibniz_pow,show 2*(i+1)+1=2*i+1+2 by omega,
      pow_add _ (2*i+1) 2,pow_succ _ (2*i),Nat.add_sub_cancel]
    simp only [nsmul_eq_mul,smul_eq_mul]
    ring
end TarDX

end Band78A1.Chart90
end


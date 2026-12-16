import ProximityPrize.SubmissionLower.TarCount90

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
open P1 (K I node p)
open MvPolynomial
variable {n g H : ℕ} {U:Finset K} {s:K→Polynomial K}

def param (n:ℕ) : ParameterRing n →+* SourceRing n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L FX)) (fun i=>MvPolynomial.X (some i))
theorem param_bound {q:ParameterRing n} {e:ℕ} (hq:q.totalDegree≤e) :
    param n q∈box n 0 e :=by
  let f := optionEquivLeft FX (Fin n)
  have he : f.toRingEquiv.toRingHom.comp (param n)=Polynomial.C.comp (MvPolynomial.map (algebraMap L FX)) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [f,param]
    · intro i;simp [f,param]
  have h0:f (param n q)=Polynomial.C (MvPolynomial.map (algebraMap L FX) q):=RingHom.congr_fun he q
  rw [mem_restrictBidegree]
  intro m hm
  have hc : m.some ∈ ((f (param n q)).coeff (m none)).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    have h := optionEquivLeft_coeff_coeff FX (param n q) (m none) m.some
    rw [Finsupp.optionElim_some] at h
    exact h.trans_ne hm
  rw [h0,Polynomial.coeff_C] at hc
  split_ifs at hc with hd
  · exact ⟨hd.le,(le_totalDegree (MvPolynomial.support_map_subset _ _ hc)).trans hq⟩
  · simp at hc
theorem param_mark (q:ParameterRing n) (t:Fin n→ L) (S:Polynomial K) :
    markEval t S (param n q)=algebraMap L FX (MvPolynomial.eval t q):=by
  have he : (markEval t S).comp (param n)=(algebraMap L FX).comp (MvPolynomial.eval t) :=by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [param]
    · intro j;simp [param];rfl
  exact RingHom.congr_fun he q
variable {W:Type*} [Field W] {D:Derivation ℕ W W}
  {ι:FX→+*W} {φ:SourceRing n →+*W}
theorem base_const {a:L} (h:Evaluates D ι φ) : D (ι (algebraMap L FX a))=0:=by
  have c:CharP W K1.p:=charP_of_injective_ringHom (ι.comp seedEmbedding).injective K1.p
  obtain ⟨b,rfl⟩:=IsAlgClosed.exists_pow_nat_eq a (n:=K1.p) (by decide)
  rw [map_pow,map_pow,D.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero W K1.p,zero_mul]
theorem param_const (h:Evaluates D ι φ) (q:ParameterRing n) : D (φ (param n q))=0:=by
  induction q using MvPolynomial.induction_on with
  | C a =>simp [param,h.coeff,base_const h]
  | add p q hp hq =>rw [map_add,map_add,map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    have e:param n (MvPolynomial.X i)=MvPolynomial.X (some i):=by simp [param]
    rw [map_mul,map_mul,D.leibniz,e,h.zero,hp,smul_zero,smul_zero,zero_add]
end TarDX

end Band78A1.Chart90
end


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
def clear90 {R : Type*} [CommRing R] (A B : R) (Q : R[X]) (J : ℕ) : R :=
  Q.sum (fun j c => c * B^j * A^(J-j))

theorem map_clear90 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B:R) (v:S) (hv:f A*v=f B) (Q:R[X]) (J:ℕ) (bound:Q.natDegree≤J) :
    f (clear90 A B Q J) = (f A)^J * Q.eval₂ f v := by
  rw [clear90,Polynomial.sum_def,map_sum,eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have le: i≤J := (le_natDegree_of_mem_supp i hi).trans bound
  rw [map_mul,map_mul,map_pow,map_pow,←hv,mul_pow]
  have full : (f A)^i*(f A)^(J-i)=(f A)^J := by rw [←pow_add];congr 1;omega
  linear_combination (f (Q.coeff i))*v^i*full


variable {R W:Type*} [CommRing R] [Field W] (φ:R→+*W)
theorem rational_separator (P:R[X]) (M:R→Prop) (bp:∀i,M (P.coeff i))
    (nz:P.map φ≠0) (v:W) (vn:v≠0) (ev:P.eval₂ φ v=0) :
    ∃ c:R, M c ∧ φ c≠0 ∧ ∀A B:R, φ A*v=φ B →
      ∀{F:Type*} [Field F] (ψ:R→+*F), (∀z,φ z=0→ψ z=0) →
      ψ A≠0 → ψ B=0 → ψ c=0 := by
  by_cases z:φ (P.coeff 0)=0
  · have eq:P=Polynomial.X*P.divX+C (P.coeff 0):=(X_mul_divX_add P).symm
    have pe: P.divX.eval₂ φ v=0:=by
      conv at ev => lhs;rw [eq]
      rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,z,add_zero] at ev
      exact (mul_eq_zero.mp ev).resolve_left vn
    have pn:P.divX.map φ≠0:=by
      intro pe
      apply nz
      rw [eq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,z,pe,map_zero,mul_zero,add_zero]
    have pp:0<P.natDegree:=by
      by_contra! h
      obtain ⟨c,rfl⟩:=natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      rw [coeff_C_zero] at z
      exact nz (by rw [Polynomial.map_C,z,map_zero])
    exact rational_separator P.divX M (fun i=>by rw [coeff_divX];apply bp) pn v vn pe
  refine ⟨P.coeff 0,bp 0,z,?_⟩
  intro A B hA F inst ψ hψ an bz
  have hc:=map_clear90 φ A B v hA P P.natDegree le_rfl
  rw [ev,mul_zero] at hc
  have e:=map_clear90 ψ A B 0 (by rw [mul_zero,bz]) P P.natDegree le_rfl
  rw [hψ _ hc,eval₂_at_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ an)
termination_by P.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one];omega
end TarDX


namespace TarDX
variable {R W:Type} [CommRing R] [Field W] (φ:R→+*W) {g:ℕ}
open K1_14 (FX)
theorem polynomial_separator {n:ℕ} (f:K1_14_2_4.SourceRing n→+*W)
    (q:Fin (g+1)→K1_14_2_4.SourceRing n)
    (bq:∀k,q k∈K1_14_2_4_2.box n 0 192) (nz:∃k,f (q k)≠0)
    (x:FX) (v:W) (vn:v≠f (MvPolynomial.C x))
    (ev:(∑ k:Fin (g+1),f (q k)*v^k.val)=0) :
    ∃ c:K1_14_2_4.SourceRing n, c∈K1_14_2_4_2.box n 0 192 ∧ f c≠0 ∧
      ∀A B,f A*v=f B →
      ∀ (ψ:K1_14_2_4.SourceRing n →+* FX), (∀z,f z=0→ψ z=0) →
      ψ A≠0 → ψ B=ψ A*ψ (MvPolynomial.C x) → ψ c=0 := by
  let R:=K1_14_2_4.SourceRing n
  let r:FX→+*R:=MvPolynomial.C
  let Q : R[X] :=∑k:Fin (g+1), C (q k)*((Polynomial.X+C x)^k.val).map r
  have mq:∀j,Q.coeff j∈K1_14_2_4_2.box n 0 192:=by
    intro j
    unfold Q
    rw [Polynomial.finsetSum_coeff]
    apply Submodule.sum_mem
    intro k _
    rw [coeff_C_mul,coeff_map,mul_comm]
    unfold r
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (bq k)
  have nq:Q.map f≠0:=by
    intro z
    let A:W[X]:=∑k:Fin (g+1), C (f (q k))*Polynomial.X^k.val
    have e:taylor (f (r x)) A=Q.map f:=by
      simp only [A,Q,map_sum,taylor_mul,taylor_pow,taylor_C,taylor_X,
        Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_add,Polynomial.map_X]
    have hn:=congrArg (taylor (-(f (r x)))) (e.trans z)
    rw [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at hn
    obtain ⟨k,hk⟩:=nz
    apply hk
    have eq:=congrArg (fun p:W[X]=>p.coeff k.val) hn
    simpa only [A,Polynomial.finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,if_true,coeff_zero] using eq
  have eq:Q.eval₂ f (v-f (r x))=0:=by
    simp only [Q,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_add,eval₂_X,
      Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,sub_add_cancel]
    exact ev
  obtain ⟨c,hc,cn,sep⟩ := rational_separator f Q _ mq nq _ (sub_ne_zero.mpr vn) eq
  refine ⟨c,hc,cn,?_⟩
  intro A B he ψ hψ an bz
  apply sep A (B-A*r x) (by rw [mul_sub,map_sub,map_mul,he]) ψ hψ an
  rw [map_sub,map_mul,bz,sub_self]
end TarDX

end Band78A1.Chart90
end


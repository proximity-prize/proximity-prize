import ProximityPrize.SubmissionLower.TarFrame90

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

open K1_14_6_1 (derivativeAt Dx Dx_mul rationalJet rationalJet_incl)
variable {W:Type} [Field W] {A:RegularChart U s g H n} {d r:ℕ}
namespace Frame
variable (b:Frame A W)

abbrev paramAt (A:RegularChart U s g H n) : U → Fin n → L :=fun a=>A.parameter a.val
abbrev shifted (s:K→Polynomial K) (z:K) (a:U):Polynomial L:=
  Polynomial.taylor (algebraMap K L z) (liftPoly (s a.val))
theorem compress (A:RegularChart U s g H n) (gc:g≤80) (dc:d≤133670)
    (hu:U.Nonempty) (sd:∀a∈U,(s a).natDegree≤d) (z:K) :
    ∃ B, Narrow (paramAt A) (shifted s z) g 1800000000 B ∧
      ∃ k a,(B k a).coeff 0≠0:=by
  let : Nonempty U:=Finset.nonempty_coe_sort.mpr hu
  have sm:Fintype.card U<2^192:=by
    rw [Fintype.card_coe]
    have hcard:= Finset.card_le_univ U
    rw [show Fintype.card K = K1.p^6 by exact KoalaBear.card_ext6] at hcard
    exact hcard.trans_lt (by decide)
  obtain ⟨B,hb⟩:=narrow_chart A.equation A.equation_degree (paramAt A)
    (fun a=>liftPoly (s a.val))
    (fun a=>Polynomial.natDegree_map_le.trans (sd _ a.property))
    (fun a=>A.root _ a.property) (fun a=>A.simple _ a.property)
    sm (by decide:0<1800000000) (chart_r gc dc).1
  exact narrow_clear (narrow_shift hb (algebraMap K L z))
abbrev powerX (j:ℕ) (z:K):SourceRing n :=
  MvPolynomial.C ((center-seedEmbedding z)^j)
def traceQ (q:Fin (g+1)→ℕ→ParameterRing n) (z:K) (r:ℕ):SourceRing n:=
  ∑k:Fin (g+1),(∑j∈range r,param n (q k j)*powerX j z)*ordinate^k.val

theorem trace_bound (q:Fin (g+1)→ℕ→ParameterRing n) (z:K) (r:ℕ)
    (qb:∀k i,(q k i).totalDegree≤192) : traceQ q z r∈box n g 192:=by
  apply Submodule.sum_mem
  intro k _
  have hv:(∑j∈range r,param n (q k j)*powerX j z)∈box n 0 192:=by
    apply Submodule.sum_mem
    intro i _
    rw [mul_comm,powerX,←MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (param_bound (qb k i))
  have h:=mul_mem_restrictBidegree hv (box_pow ordinate_mem k.val)
  exact mem_restrictBidegree_mono h (by omega) (by omega)
end Frame
end TarDX

end Band78A1.Chart90
end


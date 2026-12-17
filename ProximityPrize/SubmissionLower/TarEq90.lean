import ProximityPrize.SubmissionLower.TarMark90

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

def base (z:K) (d:ℕ) : W := (flow b.D (b.ι (center-seedEmbedding z)) (b.φ ordinate) d).eval 0
theorem root_equation (hg:0<g) (gc:g≤80) (hd:100≤d) (dc:d≤133730)
    (ub:fee g d*H<U.card) (sd:∀a∈U,(s a).natDegree≤d)
    (z:K) : ∃ q:Fin (g+1)→SourceRing n,
      (∀k,q k∈box n 0 192) ∧ (∃k,b.φ (q k)≠0) ∧
      (∑k:Fin (g+1), b.φ (q k)*(b.base z d)^k.val) =0:=by
  have sm:d<K1.p:=dc.trans_lt (by decide)
  have hc : CharP W K1.p:=charP_of_injective_ringHom (b.ι.comp seedEmbedding).injective K1.p
  obtain ⟨B,h,⟨k,a,ha⟩⟩:=compress A gc dc
    (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ub)) sd z
  choose q qb eq using fun k j=> tspace_mem.mp (h.1 k j)
  refine ⟨fun i=>param n (q i 0),fun i=>param_bound (qb i 0),⟨k,?_⟩,?_⟩
  · intro hn
    have e:=b.specialise hn a.property
    rw [param_mark] at e
    apply ha
    exact (eq k 0 a).symm.trans ((algebraMap L FX).injective (e.trans (map_zero _).symm))
  let r:=1800000000
  have pf : b.φ (traceQ q z r)=0:=by
    have bb:192*(g*H)+g*H<U.card:=by
      refine lt_of_le_of_lt ?_ ub
      rw [←mul_assoc,←add_mul]
      apply Nat.mul_le_mul_right
      unfold fee
      nlinarith only [Nat.mul_le_mul (show 193≤2*d+1 by omega) (show g≤2*g-1 by omega)]
    exact b.inside hg (by decide:0<192) (trace_bound _ _ r qb) bb
      (fun a ha=>trace_mark z B h q eq ⟨a,ha⟩)
  apply power_transport b.D hg sm (chart_r gc dc).2 _ _ (b.dx_origin z)
    (b.stationary hg hd ub sd) (fun i j=>b.φ (param n (q i j))) (by decide)
    (fun i j=>param_const b.ev _)
  simp only [traceQ,powerX,map_sum,map_mul,b.ev.coeff,map_pow] at pf
  exact pf
end Frame
end TarDX

end Band78A1.Chart90
end


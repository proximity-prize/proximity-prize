import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertAlgHom

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 860000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial (affineHilbertPolynomial affineHilbertFunction)
open Polynomial Filter
theorem growth_bound{q:ℕ}{d m:ℕ}(hd':0<d)(hm:0< m)(hqm:m<q^d){E:Type} [Field E](P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=d)(hq:1<q)(D:ℕ)
  (hh:∀n:ℕ,affineHilbertFunction P (q*n)≤ m*affineHilbertFunction P (D+n)):
  False:=by
 have hp:P≠ ⊤ := by
  intro he
  rw[he,MvPolynomial.affineHilbertPolynomial_top,natDegree_zero] at hd
  exact hd'.ne hd
 let H:=affineHilbertPolynomial P
 have hl:0<H.leadingCoeff:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp
 have hq':(1:ℚ)<q:=by exact_mod_cast hq
 have h0:(q:ℚ)≠0:=(lt_trans zero_lt_one hq').ne'
 let A:=H.comp (C (q:ℚ)*X)
 have hm':(m:ℚ)≠0:=by exact_mod_cast hm.ne'
 let B:=C (m:ℚ)*taylor (D:ℚ) H
 have ha:A.natDegree=d:=by
  dsimp only[A]
  rw[natDegree_comp,natDegree_C_mul_X _ h0,mul_one]
  exact hd
 have hb:B.natDegree=d:=by
  dsimp only[B]
  rw[natDegree_C_mul hm',natDegree_taylor]
  exact hd
 have hc:A.coeff d≤B.coeff d:=by
  refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le ha.le hb.le ?_
  obtain⟨N,hN⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial P
  filter_upwards [eventually_ge_atTop N] with n hn
  have hqn:n≤q*n:=Nat.le_mul_of_pos_left n (zero_lt_one.trans hq)
  dsimp only[A,B,H]
  rw[eval_comp,eval_mul,eval_C,eval_X, ←Nat.cast_mul,hN _ (hn.trans hqn),
   eval_mul,eval_C,taylor_eval,add_comm, ←Nat.cast_add,
   hN _ (hn.trans (Nat.le_add_left n D))]
  exact_mod_cast hh n
 have hca:A.coeff d=H.leadingCoeff*(q:ℚ)^d:=by
  have h':A.coeff d=A.leadingCoeff:=by rw[←ha,coeff_natDegree]
  rw[h']
  dsimp only[A]
  rw[leadingCoeff_comp (by rw[natDegree_C_mul_X _ h0];decide),leadingCoeff_C_mul_X]
  rw[show H.natDegree=d from hd]
 have hcb:B.coeff d=m*H.leadingCoeff:=by
  dsimp only[B]
  rw[coeff_C_mul, ←(show H.natDegree=d from hd),coeff_taylor_natDegree]
 rw[hca,hcb,mul_comm _ H.leadingCoeff] at hc
 exact(not_lt.mpr hc) (mul_lt_mul_of_pos_left (by exact_mod_cast hqm) hl)

theorem growth_absurd{E:Type} [Field E]{q:ℕ}(P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=2)(hq:1<q)(D:ℕ)
  (hh:∀n:ℕ,affineHilbertFunction P (q*n)≤q*affineHilbertFunction P (D+n)):
  False:=by
 exact growth_bound (d:=2) (m:=q) (by decide) (zero_lt_one.trans hq)
  (by rw[pow_two];exact lt_mul_of_one_lt_right (zero_lt_one.trans hq) hq) P hd hq D hh

theorem growth_absurd_one{E:Type} [Field E]{q:ℕ}(P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=1)(hq:1<q)(D:ℕ)
  (hh:∀n:ℕ,affineHilbertFunction P (q*n)≤affineHilbertFunction P (D+n)):
  False:=by
 exact growth_bound (d:=1) (m:=1) (by decide) (by decide)
  (by simpa using hq) P hd hq D (by simpa using hh)

end Aster71.Layers.Frob
end
#print axioms Aster71.Layers.Frob.growth_absurd
#print axioms Aster71.Layers.Frob.growth_absurd_one

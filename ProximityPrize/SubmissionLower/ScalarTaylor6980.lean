import ProximityPrize.SubmissionLower.ScalarBlocks6980
import ProximityPrize.SubmissionLower.Port80_11

/-!
# Short Taylor tests for regular scalar factors at agreement 179633

Adapted from the independent lean79 ScalarTaylor6979 argument. The generic
Taylor numerator and Hasse pivot bounds are from the public 69.78 lower
foundation of SinatrasC (26c6d07). The cap and index slopes here specialize
the calculation of r2wholek01, PROOF §3.

Use initial equations over the algebraic closure of K(X). At prefix
length l we can clear every Taylor entry with the same separant power
2(l-3), where subtraction is in the naturals. The exponent vanishes
for the three initial coordinates.
-/

namespace Koala6980.Join01
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open i4 (K Node node nU k p embed center BL close)
open Part07 (A)
open Part11 (Msg Word Prefixes BoxTests)
open P5_8 (Equation caps)
open apQ (RG ahT T4 dR)
open PolynomialDifferential MvPolynomial

theorem centre_away (i:Node):embed (node i) ≠ center:=by
  intro h
  change RG (Polynomial.C (node i)) = RG Polynomial.X at h
  exact Polynomial.X_sub_C_ne_zero (node i) (sub_eq_zero.mpr (apQ.bch h.symm))

private theorem eval_physical (f:Msg): (f.map embed).eval center = RG f:=by
  rw [Polynomial.eval_map]
  change Polynomial.eval₂RingHom embed center f = RG f
  have e:Polynomial.eval₂RingHom embed center = RG:=by
    apply Polynomial.ringHom_ext
    · intro a
      change Polynomial.eval₂ embed center (Polynomial.C a) = RG (Polynomial.C a)
      rw [Polynomial.eval₂_C]
      rfl
    · change Polynomial.eval₂ embed center Polynomial.X = RG Polynomial.X
      rw [Polynomial.eval₂_X]
      rfl
  rw [e]

private theorem initial_value (f:Msg):ahT f 0 = RG f:=by
  change Polynomial.hasseCoeffAt center 0 (f.map embed) = RG f
  rw [Polynomial.hasseCoeffAt_apply,Polynomial.hasseDeriv_zero']
  exact eval_physical f

theorem jets_injective:Function.Injective ahT:=by
  intro f g h
  apply apQ.bch
  rw [← initial_value,← initial_value,h]

/-- Convert the native derivative index to the concrete ternary box. -/
theorem in_box {P:BL 2} {B J:ℕ}
    (hb:P.totalDegree ≤ B) (hj:P.weightedTotalDegree Fin.val ≤ J) :
    P ∈ restrictSupport nU (Part11.box B J):=by
  have h:=aFz.aIz.mpr (show P.totalDegree ≤ B ∧ P.weightedTotalDegree Fin.val ≤ J ∧
      P.degreeOf (Fin.last 2) ≤ P.degreeOf (Fin.last 2) from ⟨hb,hj,le_rfl⟩)
  intro u hu
  obtain ⟨ht,hi,_⟩:= (mem_restrictSupport_iff nU).mp h hu
  refine ⟨ht,?_⟩
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three] at hi
  change u 0 * 0 + u 1 * 1 + u 2 * 2 ≤ J at hi
  change u 1 + 2 * u 2 ≤ J
  omega

private theorem weight_image {G:Equation} {J:ℕ} (h: (caps G).J ≤ J) :
    (dR G).weightedTotalDegree (amZ.kO 0 1 3) ≤ J:=by
  have e:amZ.kO 0 1 3 = i4.indexWeight:=by
    funext i
    cases i <;> simp [amZ.kO,i4.indexWeight]
  rw [e,dR,weightedTotalDegree,support_map_of_injective G embed.injective]
  exact h

private theorem index_image:amZ.U6 0 1 (2+1) = Fin.val:=by
  funext i
  simp [amZ.U6]

private theorem exponent_ok (l:ℕ):TaylorExponentSufficient 2 l (2*(l-3)):=by
  intro i
  have hi:=i.isLt
  omega

private theorem sep_box {G:Equation} {B J:ℕ}
    (hb: (caps G).B ≤ B) (hj: (caps G).J ≤ J) (l:ℕ) :
    T4 G ^ (2*(l-3)) ∈ restrictSupport nU
      (Part11.box (1 + (2*B-2)*(l-3)) (2 + (2*J-3)*(l-3))):=by
  have h₁: (T4 G).totalDegree ≤ B - 1:=
    (totalDegree_initialJetSeparant_le center (dR G)).trans
      (Nat.sub_le_sub_right ((jetTotalDegree_map_le embed G).trans hb) 1)
  have h₂: (T4 G).weightedTotalDegree Fin.val ≤ J - 2:=by
    simpa only [T4,index_image,zero_add,one_mul] using
      (amZ.b6g 0 1 center (dR G)).trans (Nat.sub_le_sub_right (weight_image hj) (0+1*2))
  apply in_box
  · refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ h₁).trans ?_)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (by omega:2*(B-1) ≤ 2*B-2)).trans (Nat.le_add_left _ _)
  · refine (weightedTotalDegree_pow_le Fin.val _ _).trans ((Nat.mul_le_mul_left _ h₂).trans ?_)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (by omega:2*(J-2) ≤ 2*J-3)).trans (Nat.le_add_left _ _)

private theorem numerator_box {G:Equation} {B J:ℕ}
    (hb: (caps G).B ≤ B) (hj: (caps G).J ≤ J) (hj2:2 ≤ J) {l:ℕ} (i:Fin l) :
    commonTaylorNumerator center (dR G) (2*(l-3)) i.val ∈ restrictSupport nU
      (Part11.box (1 + (2*B-2)*(l-3)) (2 + (2*J-3)*(l-3))):=by
  have ht:jetTotalDegree (dR G) ≤ B:= (jetTotalDegree_map_le embed G).trans hb
  apply in_box
  · apply (totalDegree_commonTaylorNumerator_le center (dR G) (exponent_ok l i)).trans
    rw [rationalTaylorCutDegreeBound]
    apply Nat.add_le_add_left
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega:2*(jetTotalDegree (dR G)-1) ≤ 2*B-2)
  · have h:=amZ.dN8 0 1 J l (2*(l-3)) center (dR G) (exponent_ok l)
      (by omega) (weight_image hj) i
    simp only [index_image,zero_add,one_mul,add_zero] at h
    have hi:=i.isLt
    have eq:2*J-3 = 2*(J-2)+1:=by omega
    refine h.trans ?_
    rw [eq,Nat.add_mul,one_mul,mul_right_comm 2 (l-3) (J-2)]
    omega

/-- A regular solution supplies all Taylor coefficients at the generic centre.
The binomial pivot check uses only orders strictly below k. -/
private theorem taylor_reads {G:Equation} {f:Msg}
    (hz:differentialSpecialization G f = 0)
    (hs:MvPolynomial.eval (ahT f) (T4 G) ≠ 0) {j:ℕ} (hj:j < k) :
    rationalTaylorCoefficient center (dR G) (ahT f) j =
      (Polynomial.taylor center (f.map embed)).coeff j:=by
  have hsol:differentialSpecialization (dR G) (f.map embed) = 0:=by
    rw [dR,← map_differentialSpecialization,hz,Polynomial.map_zero]
  have hsep:jetEvaluation (separant (dR G) (Fin.last 2)) center (ahT f) ≠ 0:=by
    rw [← aeval_initialJetSeparant,MvPolynomial.aeval_eq_eval]
    exact hs
  let _:CharP nU p:=charP_of_injective_ringHom embed.injective p
  refine rationalTaylorCoefficient_eq_solution center (dR G) (f.map embed) hsol hsep j ?_
  intro i hi hle
  exact yP.bQq.c1j 2 le_rfl i hi (Nat.lt_succ_of_lt (hle.trans_lt hj))

theorem regular_prefixes {G:Equation} {T:Finset Msg} {B J:ℕ}
    (hb: (caps G).B ≤ B) (hj: (caps G).J ≤ J) (hj2:2 ≤ J)
    (hon: ∀ f ∈ T,differentialSpecialization G f = 0)
    (hreg: ∀ f ∈ T,MvPolynomial.eval (ahT f) (T4 G) ≠ 0) :
    Prefixes embed center T ahT (fun l => restrictSupport nU
      (Part11.box (1 + (2*B-2)*(l-3)) (2 + (2*J-3)*(l-3)))):=by
  intro l _ hk
  refine ⟨T4 G ^ (2*(l-3)),sep_box hb hj l,
    fun i => commonTaylorNumerator center (dR G) (2*(l-3)) i.val,
    fun i => numerator_box hb hj hj2 i,?_⟩
  intro f hf
  have hsep:aeval (ahT f) (initialJetSeparant center (dR G)) ≠ 0:=by
    rw [MvPolynomial.aeval_eq_eval]
    exact hreg f hf
  refine ⟨?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ hsep
  · intro i
    rw [aeval_commonTaylorNumerator center (dR G) (ahT f) (exponent_ok l i) hsep,
      map_pow,taylor_reads (hon f hf) (hreg f hf) (i.isLt.trans_le hk)] <;> rfl

theorem regular_tests {G:Equation} {word:Word} {T:Finset Msg} {B J:ℕ}
    (ht: (T:Set Msg) ⊆ close A word)
    (hb: (caps G).B ≤ B) (hj: (caps G).J ≤ J) (hj2:2 ≤ J)
    (hon: ∀ f ∈ T,differentialSpecialization G f = 0)
    (hreg: ∀ f ∈ T,MvPolynomial.eval (ahT f) (T4 G) ≠ 0) :
    BoxTests word T ahT (2*B-2) (2*J-3):=
  Part11.boxTests_of_prefix centre_away ht (regular_prefixes hb hj hj2 hon hreg)

/-- Specialization to the full descended equation. The last cap 23
already follows from index 46 for ternary weighted monomials. -/
theorem point_regular_tests {G:Equation} {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word)
    (hd:P5_8_3.dM (caps G) ⟨147,46,23⟩)
    (hon: ∀ f ∈ T,differentialSpecialization G f = 0)
    (hreg: ∀ f ∈ T,MvPolynomial.eval (ahT f) (T4 G) ≠ 0) :
    BoxTests word T ahT 292 89:=
  regular_tests (B:=147) (J:=46) ht hd.1 hd.2.1 (by decide) hon hreg

open scoped Classical

/-- The same regular solution gives the exact filtration test needed
by the mixed count on the geometric image. -/
theorem point_image_tests {G:Equation} {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word)
    (hd:P5_8_3.dM (caps G) ⟨147,46,23⟩)
    (hon: ∀ f ∈ T,differentialSpecialization G f = 0)
    (hreg: ∀ f ∈ T,MvPolynomial.eval (ahT f) (T4 G) ≠ 0) :
    Part11.Mixed.Tests (Part11.Mixed.Box.windows nU 292 89 (by decide) (by decide))
      (T.image ahT) Part11.rate:=
  Part11.proper_tests ht jets_injective.injOn (point_regular_tests ht hd hon hreg)

/-- Parameters of the first-order plane elimination on the whole
descended box. They depend only on the caps of the source. -/
theorem point_plane_dimensions {s:i4.Source}
    (hb:s.B = 147) (hj:s.J = 46) (hc:s.C = 23) :
    i4.H s = 6086 ∧ i4.I₁ s = 1012 ∧
    i4.a₁ s = 1595115816 ∧ i4.d₁ s = 265153600 ∧ i4.R₁ s = 2959646572192:=by
  simp only [i4.R₁,i4.d₁,i4.a₁,i4.H,i4.I₁,hb,hj,hc] <;> decide

theorem point_plane_price {s:i4.Source}
    (hb:s.B = 147) (hj:s.J = 46) (hc:s.C = 23) :
    i4.errors A * i4.R₁ s + i4.gap A * i4.H s ^ 2 < i4.gap A * 5028730221682:=by
  obtain ⟨h,_,_,_,r⟩:=point_plane_dimensions hb hj hc
  rw [h,r]
  decide


end
end Koala6980.Join01

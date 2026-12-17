import ProximityPrize.SubmissionLower.Link14Proper

/-! A single cleared expansion in the physical ring gives both a
proper value section and the inverse to the projection at every
regular mark. The degree argument uses the graph direction (b-1,j-2,1). -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset Polynomial
open K1_13 (Geom Row atJet jet extend embed taylorLength)
open K1_13_6 (GenericField separant jetNumerator eval_jetNumerator)
open K1_13_6_3 (CoeffIdeal CoeffRing coeffPoint freshImage markPoint)
open K1_13_7_1 (ordinary_eq_hasse factorial_cast_ne_zero jet_bound topPartial_bound)
open Proof04 (rowMap deg idx chartSlices up)
open Solve14 (lifted point graph openCoord)
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le zeroLocus)
open scoped Classical BigOperators

variable {F:Row 4} {T:Polynomial Geom} {A:CoeffIdeal} {P:Ideal Five}

def paddedOrd (F:Row 4) (i:Fin 133500):Row 4:=
  separant F ^ (2*(133500-i.val)) * jetNumerator F i.val

def cleared (F:Row 4) (i:Fin 133500):Row 4:=
  MvPolynomial.C (C (i.val.factorial:Geom)⁻¹) * paddedOrd F i

theorem cleared_eval (hf:atJet F T = 0) (i:Fin 133500) :
    atJet (cleared F i) T = atJet (separant F) T ^ 267000 * hasseDeriv i.val T:=by
  have nz:=factorial_cast_ne_zero (i.isLt.trans (by decide:133500 < K1.p))
  have inv:C (i.val.factorial:Geom)⁻¹ * C (i.val.factorial:Geom) = 1:=by
    rw [← map_mul,inv_mul_cancel₀ nz,map_one]
  unfold cleared paddedOrd
  conv_lhs => unfold atJet
  rw [map_mul,MvPolynomial.eval_C,map_mul,map_pow]
  change _ * (atJet (separant F) T ^ _ * atJet (jetNumerator F i.val) T) = _
  rw [eval_jetNumerator _ _ hf,ordinary_eq_hasse]
  calc
    _ = (C (i.val.factorial:Geom)⁻¹ * C (i.val.factorial:Geom)) *
        ((atJet (separant F) T ^ (2*(133500-i.val)) *
          atJet (separant F) T ^ (2*i.val)) * hasseDeriv i.val T):=by ac_rfl
    _ = _:=by rw [inv,one_mul,← pow_add,← Nat.mul_add,Nat.sub_add_cancel i.isLt.le,show 2*133500 = 267000 by rfl]

def expansion (F:Row 4):Polynomial (Row 4):=
  ∑ i:Fin 133500,monomial i.val (cleared F i)

theorem expansion_map (hd:T.natDegree < 133500) (hf:atJet F T = 0) :
    (expansion F).map (MvPolynomial.eval (jet T:Fin 4 → Polynomial Geom)) =
    C (atJet (separant F) T ^ 267000) * taylor Polynomial.X (T.map C):=by
  let U:=taylor (Polynomial.X:Polynomial Geom) (T.map (C:Geom →+* Polynomial Geom))
  have co (i:ℕ):U.coeff i = hasseDeriv i T:=by
    unfold U
    rw [taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
  have degU:U.natDegree < 133500:=by
    unfold U
    rw [natDegree_taylor]
    exact natDegree_map_le.trans_lt hd
  have eq: (∑ j:Fin 133500,monomial j.val (hasseDeriv j.val T)) = U:=by
    simp only [← co]
    rw [Fin.sum_univ_eq_sum_range (fun n:ℕ => monomial n (U.coeff n))]
    exact (U.as_sum_range' _ degU).symm
  change _ = C _ * U
  rw [← eq,Finset.mul_sum,expansion,Polynomial.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial,Polynomial.C_mul_monomial]
  exact congrArg (monomial i.val) (cleared_eval hf i)

def recover (F:Row 4) (i:Fin taylorLength):Row 4:=
  (taylor (-MvPolynomial.C (Polynomial.X:Polynomial Geom)) (expansion F)).coeff i.val

theorem recover_eval (hd:T.natDegree < 133500) (hf:atJet F T = 0)
    (i:Fin taylorLength) :
    atJet (recover F i) T = C (T.coeff i.val) * atJet (separant F) T ^ 267000:=by
  unfold atJet recover
  rw [← Polynomial.coeff_map,Polynomial.map_taylor,map_neg,MvPolynomial.eval_C,
    expansion_map hd hf,taylor_mul,taylor_C,taylor_taylor]
  simp only [neg_add_cancel,add_neg_cancel,taylor_zero]
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map,mul_comm] <;> rfl

theorem represent (F:Row 4) (p:CoeffRing) :
    ∃ (n:ℕ) (R:Row 4),∀ T:Polynomial Geom,T.natDegree < 133500 → atJet F T = 0 →
      atJet R T = C (MvPolynomial.eval (coeffPoint T) p) * atJet (separant F) T ^ n:=by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,MvPolynomial.C (C c),by intros; simp [atJet]⟩
  | add p q h₁ h₂ =>
    obtain ⟨n,R,hR⟩:=h₁
    obtain ⟨m,S,hS⟩:=h₂
    refine ⟨n+m,R * separant F ^ m + S * separant F ^ n,fun T hd hf => ?_⟩
    simp only [atJet,map_mul,map_pow,map_add]
    have h:=hR T hd hf
    have k:=hS T hd hf
    unfold atJet at h k
    rw [h,k,pow_add]
    ring
  | mul_X p i ih =>
    obtain ⟨n,R,hR⟩:=ih
    refine ⟨n+267000,R*recover F i,fun T hd hf => ?_⟩
    have h:=hR T hd hf
    have k:=recover_eval hd hf i
    unfold atJet at h k ⊢
    rw [map_mul,h,k,map_mul,MvPolynomial.eval_X,map_mul,pow_add]
    unfold coeffPoint
    exact mul_mul_mul_comm _ _ _ _

theorem Model.all_marks (m:Model F A) (short:Short A) (ctr:P.comap up = shadow A)
    {s:Join03.Messages} {a:P1.K} (hd: (extend (s a)).natDegree < 133500)
    (onF:atJet F (extend (s a)) = 0) (reg:openCoord F ∉ point s a)
    (sub:P ≤ point s a):markPoint s a ∈ zeroLocus Geom A:=by
  intro p hp
  obtain ⟨n,R,hR⟩:=represent F p
  have mem:K1_13_6.toGeneric R ∈ freshImage A:=by
    refine fresh m.prime fun x hx => ?_
    rw [hR _ (short_degree short hx) (physical m.row hx),poly_coeff,
      show MvPolynomial.eval x p = 0 from hx p hp,map_zero,zero_mul]
  have hit:= (Solve14.lifted_mem R s a).mp (sub
    ((above_mem («Z» :=freshImage A) ctr.symm R).mp mem))
  rw [hR _ hd onF] at hit
  exact C_injective (((mul_eq_zero.mp hit).resolve_right
    (pow_ne_zero _ (regular_sep reg))).trans (map_zero C).symm)

def valueRow (F:Row 4) (x a:Geom):Row 4:=
  (∑ i:Fin 133500,MvPolynomial.C ((C x-Polynomial.X)^i.val) * cleared F i) -
    MvPolynomial.C (C a) * separant F ^ 267000

theorem value_eval (hd:T.natDegree < 133500) (hf:atJet F T = 0) (x a:Geom) :
    atJet (valueRow F x a) T = atJet (separant F) T ^ 267000 * C (T.eval x - a):=by
  let E:=MvPolynomial.eval (jet T:Fin 4 → Polynomial Geom)
  have id:E (∑ i:Fin 133500,MvPolynomial.C ((C x-Polynomial.X)^i.val) * cleared F i) =
      ((expansion F).map E).eval (C x-Polynomial.X):=by
    rw [map_sum,expansion,Polynomial.map_sum,Polynomial.eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    have ec (z:Polynomial Geom):E (MvPolynomial.C z) = z:=MvPolynomial.eval_C _
    rw [map_mul,ec,Polynomial.map_monomial,Polynomial.eval_monomial,mul_comm]
  have ec (z:Polynomial Geom):E (MvPolynomial.C z) = z:=MvPolynomial.eval_C _
  change E (valueRow F x a) = _
  rw [valueRow,map_sub,id,expansion_map hd hf,Polynomial.eval_mul,Polynomial.eval_C,taylor_eval]
  simp only [sub_add_cancel,add_sub_cancel]
  rw [Polynomial.eval_map_apply,map_mul,ec,map_pow]
  change _ - C a * atJet (separant F) T ^ 267000 = _
  rw [map_sub,mul_sub,mul_comm (C a)]

private theorem value_weight (w:Fin 4 → ℕ) (r:ℕ)
    (hsep:weightedTotalDegree w (separant F) ≤ r)
    (hnum: ∀ i,weightedTotalDegree w (jetNumerator F i) ≤ 1 + 2*i*r)
    (hr:0 < r) (x a:Geom):weightedTotalDegree w (valueRow F x a) ≤ 267001*r:=by
  have scalar {b:Row 4} (c:Polynomial Geom) :
      weightedTotalDegree w (MvPolynomial.C c * b) ≤ weightedTotalDegree w b:=
    (weightedTotalDegree_mul_le _ _ _).trans (by simp)
  unfold valueRow
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sub_mem
  · apply Submodule.sum_mem
    intro i _
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    unfold cleared paddedOrd
    refine (scalar _).trans ((scalar _).trans ?_)
    refine (weightedTotalDegree_mul_le _ _ _).trans ((Nat.add_le_add
      ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hsep))
      (hnum i.val)).trans ?_)
    rw [← Nat.add_assoc,add_right_comm,← Nat.add_mul,← Nat.mul_add,Nat.sub_add_cancel i.isLt.le]
    omega
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  exact (scalar _).trans ((weightedTotalDegree_pow_le _ _ _).trans
    (Nat.mul_le_mul (by decide) hsep))

private theorem cap_bound {u v M b j:ℕ} (h:u ≤ M*(b-1)) (k:v ≤ M*(j-2)) :
    Part23.firstCap u v ≤ M • Part23.graphDirection b j:=by
  intro i
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id]
  fin_cases i
  · exact h
  · exact k
  · exact Nat.zero_le _

theorem value_fits (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) (x a:Geom) :
    lifted (valueRow F x a) ∈ (Solve14.field91 F hb hj).space 267001:=by
  let b:=deg (rowMap F)
  let j:=idx (rowMap F)
  have h₁:weightedTotalDegree 1 F ≤ b:= (Proof04.rowMap_wt F 1).ge
  have h₂:weightedTotalDegree Fin.val F ≤ j:= (Proof04.rowMap_wt F Fin.val).ge
  change 2 ≤ b at hb
  change 3 ≤ j at hj
  rw [lifted,Proof04.rowMap_lift]
  apply Solve14.liftUp91 F hb hj
  apply Part23.five.mem_box.mpr
  rw [Proof04.deg_five]
  refine cap_bound (b:=b) (j:=j) (M:=267001) ?_ ?_
  · rw [deg,Proof04.rowMap_wt]
    refine value_weight (F:=F) 1 (b-1) ((topPartial_bound 1 F).trans (Nat.sub_le_sub_right h₁ 1))
      (fun k => ?_) (by omega) x a
    have h:=jet_bound 1 0 (fun _ => le_rfl) (show (1:Fin 4 → ℕ) 3 ≤ b by
      change 1 ≤ b; omega) h₁ k
    simpa only [Pi.one_apply,add_zero,mul_left_comm,mul_assoc] using h
  · rw [idx,Proof04.rowMap_wt]
    have sep:weightedTotalDegree Fin.val (separant F) ≤ j-2:=
      (topPartial_bound Fin.val F).trans ((Nat.sub_le_sub_right h₂ 3).trans (by omega))
    refine value_weight (F:=F) Fin.val (j-2) sep (fun k => ?_) (by omega) x a
    have h:=jet_bound Fin.val 1 (fun _ => le_rfl) (show (3:Fin 4).val ≤ j from hj) h₂ k
    change weightedTotalDegree Fin.val (jetNumerator F k) ≤ 0+k*(2*(j-3)+1) at h
    rw [zero_add] at h
    exact h.trans ((Nat.mul_le_mul_left k (show 2*(j-3)+1 ≤ 2*(j-2) by omega)).trans
      (by rw [mul_left_comm,← mul_assoc]; omega))

end
end Koala6979.Link14

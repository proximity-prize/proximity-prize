import ProximityPrize.SubmissionLower.QuinticSupply
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift.Strip
open Polynomial K1_13
open K1_14 (L)
open P0_9_4 (line)

private def weighedJet (V : L[X]) (i : Fin 3) := (Polynomial.X : Polynomial L)^i.val * hasseDeriv i.val V

private theorem bound (V : L[X]) (i : Fin 3) (hv : 2 ≤ V.natDegree) :
    (weighedJet V i).natDegree ≤ V.natDegree := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have := natDegree_hasseDeriv_le V i.val
  omega

private theorem top (V : L[X]) (i : Fin 3) (hv : 2 ≤ V.natDegree) :
    (weighedJet V i).coeff V.natDegree = ↑(V.natDegree.choose i.val) * V.leadingCoeff := by
  have hi : i.val ≤ V.natDegree := by omega
  rw [weighedJet,coeff_X_pow_mul',if_pos hi,hasseDeriv_coeff,Nat.sub_add_cancel hi]
  rfl

private theorem leading (U V W : L[X]) (i j k : Fin 3)
    (hu : 2 ≤ U.natDegree) (hv : 2 ≤ V.natDegree) (hw : 2 ≤ W.natDegree) :
    (weighedJet U i * weighedJet V j * weighedJet W k).coeff (U.natDegree+V.natDegree+W.natDegree) =
      ↑(U.natDegree.choose i.val)*U.leadingCoeff *
      (↑(V.natDegree.choose j.val)*V.leadingCoeff) *
      (↑(W.natDegree.choose k.val)*W.leadingCoeff) := by
  rw [coeff_mul_add_eq_of_natDegree_le
    (natDegree_mul_le.trans (Nat.add_le_add (bound _ _ hu) (bound _ _ hv))) (bound _ _ hw),
    coeff_mul_add_eq_of_natDegree_le (bound _ _ hu) (bound _ _ hv),
    top _ _ hu,top _ _ hv,top _ _ hw]

private theorem two (n : ℕ) : 2*(n.choose 2:L) = (n:L)*((n:L)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linear_combination ih

private theorem distinct {m n : ℕ} (h : m < n) (hn : n < K1.p) :
    (n:L) - m ≠ 0 := by
  rw [← Nat.cast_sub h.le]
  intro he
  have hv := (CharP.cast_eq_zero_iff L K1.p _).mp he
  exact (Nat.le_of_dvd (by omega : 0 < n-m) hv).not_gt (by omega)

private def mat (U V W : L[X]) : Matrix (Fin 3) (Fin 3) L[X] :=
  Matrix.of fun i j => weighedJet (![U,V,W] j) i

/-- The determinant has a Vandermonde leading coefficient. Scaling
each jet by its power of X keeps all three column degrees fixed. -/
private theorem independent (U V W : L[X]) (hu : 2 ≤ U.natDegree)
    (uv : U.natDegree < V.natDegree) (vw : V.natDegree < W.natDegree)
    (small : W.natDegree < K1.p) : (mat U V W).det ≠ 0 := by
  have hv : 2 ≤ V.natDegree := by omega
  have hw : 2 ≤ W.natDegree := by omega
  let d := U.natDegree+V.natDegree+W.natDegree
  have hh : 2*((mat U V W).det.coeff d) =
      U.leadingCoeff*V.leadingCoeff*W.leadingCoeff*
      ((V.natDegree:L)-U.natDegree)*((W.natDegree:L)-U.natDegree)*((W.natDegree:L)-V.natDegree) := by
    rw [Matrix.det_fin_three]
    simp only [mat,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val,coeff_add,coeff_sub,d]
    rw [mul_right_comm (weighedJet U 0) (weighedJet W 1),
      mul_comm (weighedJet V 0) (weighedJet U 1),
      show weighedJet V 0 * weighedJet W 1 * weighedJet U 2 = weighedJet U 2 * weighedJet V 0 * weighedJet W 1 by ring,
      show weighedJet W 0 * weighedJet U 1 * weighedJet V 2 = weighedJet U 1 * weighedJet V 2 * weighedJet W 0 by ring,
      show weighedJet W 0 * weighedJet V 1 * weighedJet U 2 = weighedJet U 2 * weighedJet V 1 * weighedJet W 0 by ring]
    simp only [leading U V W _ _ _ hu hv hw,Fin.val_zero,Fin.val_one,
      show (2:Fin 3).val = 2 from rfl,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,one_mul]
    generalize U.leadingCoeff = a, V.leadingCoeff = b, W.leadingCoeff = c
    linear_combination
      a*b*c*(((V.natDegree:L)-U.natDegree))*(two W.natDegree) -
      a*b*c*(((W.natDegree:L)-U.natDegree))*(two V.natDegree) +
      a*b*c*(((W.natDegree:L)-V.natDegree))*(two U.natDegree)
  intro hz
  rw [hz,coeff_zero,mul_zero] at hh
  have h₁ := distinct uv (vw.trans small)
  have h₂ := distinct (uv.trans vw) small
  have h₃ := distinct vw small
  have hU : U.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hu; omega)
  have hV : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hv; omega)
  have hW : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hw; omega)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hU hV) hW) h₁) h₂) h₃) hh.symm

private theorem direction (U V W : L[X]) (x : L) (hx : (mat U V W).det.eval x ≠ 0)
    (v : Fin 3 → L) : ∃ a b c : L, ∀ i : Fin 3,
      (jet (a • U + b • V + c • W) i).eval x = v i := by
  let A := (evalRingHom x).mapMatrix (mat U V W)
  have hdet : IsUnit A.det := by
    unfold A
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hx
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet)
  obtain ⟨a,ha⟩ := surj (fun i : Fin 3 => x^i.val * v i)
  have hx' : x ≠ 0 := by
    intro h
    subst x
    simp [mat,Matrix.det_fin_three,weighedJet] at hx
  refine ⟨a 0,a 1,a 2,fun i => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i.val hx')
  have h := congrFun ha i
  change (∑ j : Fin 3, (weighedJet (![U,V,W] j) i).eval x * a j) = _ at h
  rw [Fin.sum_univ_three] at h
  change (weighedJet U i).eval x * a 0 + (weighedJet V i).eval x * a 1 +
    (weighedJet W i).eval x * a 2 = x^i.val * v i at h
  rw [← h]
  simp only [jet,weighedJet,eval_mul,eval_pow,eval_X,map_add,map_smul,eval_add,eval_smul,smul_eq_mul]
  ring

private theorem coeff_line_through_zero (P : MvPolynomial (Fin 3) Geom) (v : Fin 3 → Geom) (j : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) P).coeff j =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P) := by
  classical
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply]
  change _ = MvPolynomial.eval₂Hom (RingHom.id _) v _
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval₂Hom_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow (Polynomial.C (R := Geom)),
    ← map_prod (Polynomial.C (R := Geom)), ← map_mul (Polynomial.C (R := Geom)), ← mul_assoc, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, RingHom.id_apply, Finsupp.degree_apply]
  split_ifs <;> simp_all
private theorem line_at_abscissa (P : Row 3) (S U : (Polynomial Geom)) (x : Geom) :
    (P0_9_4.line P S U).map (evalRingHom x) =
      MvPolynomial.eval₂ Polynomial.C (fun i : Fin 3 => Polynomial.C ((jet U i).eval x) *
        Polynomial.X) (MvPolynomial.map (evalRingHom x) (shiftJet P S)) := by
  let f := evalRingHom x
  let g (i : Fin 3) : (Polynomial Geom) := Polynomial.C (f (jet U i)) * Polynomial.X
  change (mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 3 => Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X) P) =
    MvPolynomial.eval₂Hom Polynomial.C g
      (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)) P))
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂Hom_map_hom]
  change _ = MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)) P)
  rw [MvPolynomial.map_eval₂Hom]
  have hl : (mapRingHom f).comp Polynomial.C = Polynomial.C.comp f := RingHom.ext fun p => by simp
  have hr : (MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
      Polynomial.C.comp f := RingHom.ext fun p => by simp
  rw [hl, hr]
  congr 1
  funext i
  simp [g, add_comm]

/-- It suffices to test three independent polynomial directions and all
their constant linear combinations. -/
theorem order_of_three (P : Row 3) (S U V W : L[X]) (hu : 2 ≤ U.natDegree)
    (uv : U.natDegree < V.natDegree) (vw : V.natDegree < W.natDegree)
    (small : W.natDegree < K1.p) (d : ℕ)
    (h : ∀ a b c : L, ∀ j < d, (P0_9_4.line P S (a • U + b • V + c • W)).coeff j = 0) :
    OrderAt P S d := by
  have hL := independent U V W hu uv vw small
  intro m hm
  change d ≤ m.degree
  by_contra! hlt
  have hz (x : Geom) (hx : (mat U V W).det.eval x ≠ 0) : ((shiftJet P S).coeff m).eval x = 0 := by
    let A := MvPolynomial.map (evalRingHom x) (shiftJet P S)
    let Q := MvPolynomial.homogeneousComponent m.degree A
    have hQ : Q = 0 := by
      apply (MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
      intro v
      obtain ⟨a,b,c,hv⟩ := direction U V W x hx v
      have heval := congrArg (evalRingHom x) (h a b c m.degree hlt)
      rw [map_zero, ← Polynomial.coeff_map, line_at_abscissa] at heval
      let along (u : Fin 3 → Geom) :=
        (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (u i) * Polynomial.X) A).coeff
          m.degree
      have hdir := congrArg along (funext hv)
      have hvanish : along v = 0 := hdir.symm.trans heval
      simpa only [along, coeff_line_through_zero] using hvanish
    have hcoeff := congrArg (fun F : MvPolynomial (Fin 3) Geom => F.coeff m) hQ
    simpa [Q, MvPolynomial.coeff_homogeneousComponent, A, MvPolynomial.coeff_map]
      using hcoeff
  have hzero : (shiftJet P S).coeff m = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (finite_setOfPred_isRoot hL).infinite_compl.mono ?_
    intro x hx
    exact hz x hx
  exact MvPolynomial.mem_support_iff.mp hm hzero

end Atlas71.Lift.Strip
end

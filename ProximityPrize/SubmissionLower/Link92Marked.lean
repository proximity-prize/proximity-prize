import ProximityPrize.SubmissionLower.R6966ProofNearBook

-- Source: Research6969.NearFactorPrice
section Z6969Source0429
set_option autoImplicit true
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Research6969.Link92WideFactorPrice
open Polynomial Finset
open K1 (K I p)
open K1_14 (L liftPoly)
open Lower6960
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter view view_y view_z
  MarkedFiber no_zero_degree constant_price specialize height evaluate_view evaluate
  aggregate box_iff abscissa_le_height pure_node_price_6969)
open Lower6960.Near6969Compression (escape heightCap proper_cut_price)
open RetainedLinear (GeometricallyLinear)
open CurvatureSquares (Ordinate zView xView ordEval)
open scoped Polynomial
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

abbrev agreement : ℕ := 179506
abbrev wordDegree : ℕ := 134133
abbrev rate := MarkedEvaluation.rate

private theorem node_coefficient_6971 (P : Ordinate) (i : I) (j : ℕ) :
    ((RetainedCompression.atNode P i).coeff j).natDegree≤(zView P).natDegree := by
  rw [RetainedCompression.atNode,coeff_map,coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans (CurvatureSquares.coeff_caps P j).2

private theorem root_at_node_6971 {P : Ordinate} {z : L} {S : (Polynomial K)}
    (mark : MarkedFiber P z (liftPoly S)) (i : I) :
    ((RetainedCompression.atNode P i).map (evalRingHom z)).eval (algebraMap K L (S.eval (K1.node i)))=0 := by
  let x := algebraMap K L (K1.node i)
  have commute : (specialize P z).map (evalRingHom x)=(RetainedCompression.atNode P i).map (evalRingHom z) := by
    apply Polynomial.ext
    intro n
    simp only [specialize,RetainedCompression.atNode,x,coeff_map,coe_mapRingHom,coe_evalRingHom]
    exact (CurvatureSquares.node_eval (P.coeff n) (algebraMap K L (K1.node i)) z).symm
  have value : (liftPoly S).eval x=algebraMap K L (S.eval (K1.node i)) := by
    rw [liftPoly,show x=algebraMap K L (K1.node i) from rfl,Polynomial.eval_map_apply]
  have h := congrArg (Polynomial.eval x) mark.root
  have eq := Polynomial.eval_map_apply (f:=evalRingHom x)
    (p:=specialize P z) (x:=liftPoly S)
  rw [commute,coe_evalRingHom,value] at eq
  exact eq.trans (h.trans eval_zero)

private theorem pure_node_price_6971 {w s T} (W : Word 179506 134133 w s T)
    (z : K → L) (inj : Set.InjOn z (T:Set K)) (P : Ordinate) (irr : Irreducible P)
    (pos : 0<P.natDegree) (pure : RetainedCompression.PureNodes w P)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card≤18*(zView P).natDegree+1 := by
  classical
  apply CurvatureVotes.minority_count W (by decide) (Or.inl (by decide +kernel))
  intro i
  let Q := RetainedCompression.atNode P i
  let a := Q.leadingCoeff
  let g := Q.eval (C (algebraMap K L (w i)))
  have cn (j : ℕ) : (Q.coeff j).natDegree≤(zView P).natDegree := node_coefficient_6971 P i j
  have fits : g.natDegree≤(zView P).natDegree := by
    dsimp only [g]
    rw [eval_eq_sum,Polynomial.sum_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    rw [← C_pow]
    exact (natDegree_mul_C_le ..).trans (cn j)
  by_cases nonzero : g≠0
  · left
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) g nonzero _).trans fits
    intro γ hγ
    obtain ⟨active,hit⟩ := mem_filter.mp hγ
    have hz := root_at_node_6971 (marks γ active) i
    have eq := Polynomial.eval_map_apply (f:=evalRingHom (z γ))
      (p:=Q) (x:=C (algebraMap K L (w i)))
    rw [coe_evalRingHom,eval_C] at eq
    rw [hit] at hz
    exact eq.symm.trans hz
  · right
    have qn : Q≠0 := CurvatureSquares.node_ne P irr pos _
    have an : a≠0 := leadingCoeff_ne_zero.mpr qn
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) a an _).trans
      (by simpa only [a,coeff_natDegree] using cn Q.natDegree)
    intro γ hγ
    obtain ⟨active,miss⟩ := mem_filter.mp hγ
    have hz := root_at_node_6971 (marks γ active) i
    have packed := pure i (not_ne_iff.mp nonzero)
    change Q=C a*(Polynomial.X-C (C (algebraMap K L (w i))))^P.natDegree at packed
    change (Q.map (evalRingHom (z γ))).eval (algebraMap K L ((s γ).eval (K1.node i)))=0 at hz
    rw [packed,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      eval_C,coe_evalRingHom,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ((algebraMap K L).injective.ne miss)))

theorem rate_mono : Monotone rate := by
  intro e n le
  unfold rate MarkedEvaluation.rate
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 9 le) _) (Nat.sub_le_sub_right le 1))
    (Nat.mul_le_mul_left 2 le)) 1

private theorem vote_scale : CurvatureVotes.VoteScale agreement wordDegree 18 :=
  Or.inl (by decide +kernel)

private theorem word_roots {U : Finset K} (s : K → K[X]) (label : K → L) (Q : Ordinate)
    (H : ∀ γ∈U, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    ∀ γ∈U, ordEval (label γ) ((s γ).map (algebraMap K L)) Q=0 := by
  intro γ hγ
  change Q.eval₂ (mapRingHom (evalRingHom (label γ))) (liftPoly (s γ))=0
  rw [← eval_map]
  exact (H γ hγ).root

theorem factor {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    {Q : Ordinate} (ir : Irreducible Q) (n : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : Q.natDegree≤n) (mark : ∀ γ∈T, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    T.card≤rate n*(zView Q).natDegree+(n-1)*Q.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
  · simp [empty]
  let q := view.symm Q
  let e := Q.natDegree
  let v := (zView Q).natDegree
  have qp : Irreducible q := (MulEquiv.irreducible_iff view.symm).mpr ir
  have y : q.degreeOf ordinate=e := by rw [← view_y, RingEquiv.apply_symm_apply]
  have z : q.degreeOf parameter=v := by rw [← view_z, RingEquiv.apply_symm_apply]
  have pos : 0<e := no_zero_degree (mark γ hγ)
  have tRate : 24≤rate n := (by decide : 24≤rate 3).trans (rate_mono lo)
  have vRate : 18≤rate n := (by decide : 18≤24).trans tRate
  have budget : e≤(n-1)*e := Nat.le_mul_of_pos_left _ (by omega)
  have inj : Set.InjOn label (T : Set K) := inject.injOn
  by_cases hv : v=0
  · have Sinj : Set.InjOn (fun x=>liftPoly (s x)) (T:Set K) :=
      (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn words.distinct
    exact (constant_price Q T label (fun x=>liftPoly (s x)) Sinj hv mark).trans
      (budget.trans (Nat.le_add_left ..))
  have roots := word_roots s label Q mark
  by_cases linear : e=1
  · have count := CurvatureSquares.irreducible_linear_node words (algebraMap K L) label inj
      (by decide) vote_scale Q ir linear roots
    exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vRate) (pos.trans_le budget))
  have el : 2≤e := by omega
  by_cases tall : heightCap e wordDegree < height wordDegree q
  · let param (j : T) := label j.val
    let root (j : T) := liftPoly (s j.val)
    have deg (j : T) : (root j).natDegree≤wordDegree := by
      simpa only [root,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using words.degree j.val j.property
    have rootsF (j : T) : evaluate (param j) (root j) q=0 := by
      rw [evaluate_view,RingEquiv.apply_symm_apply]
      exact (mark j.val j.property).root
    obtain ⟨G,_,nondiv,box,_,rootsG⟩ :=
      escape param root wordDegree (by decide) deg q qp.ne_zero el y z rootsF tall
    have ⟨gy,gz⟩ := (box_iff _ _ _).mp box
    have price := proper_cut_price T label (fun j=>liftPoly (s j))
      inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
      (fun j hj=>rootsG ⟨j,hj⟩)
    have ceiling : 14*e≤rate n := by
      by_cases two : e=2
      · simpa only [two] using ((by decide : 28≤rate 3).trans (rate_mono lo))
      have three : 3≤e := by omega
      have ratio : 14*e≤rate e :=
        (by decide +kernel : ∀ i : Fin 64, 3 ≤ i.val → 14*i.val ≤ rate i.val)
          ⟨_,degree.trans_lt hi⟩ three
      exact ratio.trans (rate_mono degree)
    exact (price.trans (Nat.mul_le_mul_right _ ceiling)).trans (Nat.le_add_right ..)
  · have wt := Nat.le_of_not_gt tall
    by_cases two : e=2
    · have D : 2*(xView Q).natDegree<p := by
        have a := abscissa_le_height q wordDegree
        rw [RingEquiv.apply_symm_apply] at a
        exact (Nat.mul_le_mul_left 2 (a.trans wt)).trans_lt (by rw [two]; decide)
      have count := CurvatureSquares.degree_two_count words (algebraMap K L) label inj
        (by decide) vote_scale Q ir two D roots
      have add : 2≤(n-1)*e := el.trans budget
      exact count.trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (show max 8 18≤rate n from vRate)) add)
    have three : 3≤q.degreeOf ordinate := by rw [y]; omega
    have mark' (j : K) (hj : j ∈ T) : MarkedFiber (view q) (label j) (liftPoly (s j)) := by
      simpa only [q,RingEquiv.apply_symm_apply] using mark j hj
    have charge : T.card≤rate (q.degreeOf ordinate)*(q.degreeOf parameter)+
        (q.degreeOf ordinate-1)*q.degreeOf ordinate := by
      by_cases pure : GeometricallyLinear (view q)
      · have irr : Irreducible (view q) := (MulEquiv.irreducible_iff view).mpr qp
        have pos' : 0<(view q).natDegree := by rw [view_y];omega
        have nodes := RetainedLinear.pure_of_geometrically_linear w (view q) irr pos' pure
        have bound := pure_node_price_6971 (w:=w) (s:=s) (T:=T)
          words label inj (view q) irr pos' nodes mark'
        rw [view_z] at bound
        exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((by decide : 18≤rate 3).trans (rate_mono three)))
          (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      · exact MarkedEvaluation.nonlinear_near6969 wordDegree T label inject (fun j=>liftPoly (s j)) q qp three
          (Or.inr ⟨y.symm ▸ degree.trans_lt hi, by decide⟩) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
    rw [y,z] at charge
    exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rate_mono degree))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))

/-- The factored tariff for any integral retained ordinate, with no
dependency on how the marks or the integral equation were produced. -/
theorem price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    (P : Ordinate) (pn : P≠0) (n B : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : P.natDegree≤n) (bound : (zView P).natDegree≤B)
    (marks : ∀ γ∈T, MarkedFiber P (label γ) (liftPoly (s γ))) :
    T.card≤rate n*B+(n-1)*P.natDegree := by
  have chosen := aggregate P T label (fun j=>liftPoly (s j)) (rate n) (n-1) pn marks (by
    intro Q ir dvd U sub mark
    have W : Word agreement wordDegree w s U :=
      ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.hits j (sub hj)⟩
    exact factor W label inject ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) mark)
  exact chosen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

end Research6969.Link92WideFactorPrice
end Z6969Source0429

-- Source: Research6969.NearMarked9264
section Z6969Source0437
set_option autoImplicit true
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Research6969.NearMarked92
open Polynomial Finset
open K1 (K)
open K1_14 (FX Seeds Equation graphEval atX)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree)
open Research6966.NativeMarkedTariff (width)
noncomputable section

/-- A retained root of degree at most 63 can use the same field-theoretic
price at every transition height, including roots reassigned across packets. -/
theorem count64_80 {u deleted} {M:P1.ModelAt 34203 u deleted} {Γ T:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:T⊆Γ) (hi:M.overhead.toNat≤3062)
    {f:Equation} (positive:0<f.natDegree) (separable:(f.map (algebraMap Seeds SeedField)).Separable)
    (n v x y:ℕ) (large:3≤n) (legal:n<64) (deg:f.natDegree≤n)
    (total:∀ i,(f.coeff i).totalDegree≤v) (xc:axisDegree f 0≤x) (yc:axisDegree f 1≤y)
    (small:(2*f.natDegree-1)*axisDegree f 0<K1.p)
    (roots:∀γ∈T,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    T.card≤(Link92WideFactorPrice.rate n+2*f.natDegree-1)*width v x y+(n-1)*f.natDegree := by
  classical
  have inject:Function.Injective M.label:=fun _ _ h=>sub_left_inj.mp h
  obtain ⟨S,P,inside,pn,pe,wide,marks,split⟩:=Research6966.NativeMarkedTariff.split M.label F.scalar
    inject.injOn positive separable (Research6966.NativeMarkedTariff.coeff_cap total xc yc) small roots
  have domain:S⊆Γ:=inside.trans sub
  have words:RetainedShortening.Word 179506 134133 M.word F.scalar S:=by
    refine ⟨F.distinct.mono domain,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ (domain hγ)).scalar_degree with zero|bd
      · simp [zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at bd
        omega
    · intro γ hγ
      let m:=F.mark γ (domain hγ)
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have pay:=Link92WideFactorPrice.price words (fun γ=>algebraMap K K1_14.L (M.label γ))
    ((algebraMap K K1_14.L).injective.comp inject) P pn n _ large legal (pe.le.trans deg) wide marks
  rw [pe] at pay
  apply split.trans
  calc _ ≤ (2*f.natDegree-1)*width v x y+
        (Link92WideFactorPrice.rate n*width v x y+(n-1)*f.natDegree) := Nat.add_le_add_left pay _
    _ = _ := by
      rw [show Link92WideFactorPrice.rate n+2*f.natDegree-1=
        Link92WideFactorPrice.rate n+(2*f.natDegree-1) by omega,Nat.add_mul]
      omega

end
end Research6969.NearMarked92
end Z6969Source0437

-- Source: Research6969.JointMarked92
section Z6969Source0438
set_option autoImplicit true
namespace Research6969.JointMarked92
open Research6969.JointMarked (price)
noncomputable section
open K1 (K I p)
open K1_14 (Equation Jet Seeds FX graphEval atX jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Finset Polynomial
open scoped Classical

theorem owned_count80 {u del} {M:P1.ModelAt 34203 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤3062) (f:Equation)
    (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable) (grade:f.natDegree<64)
    {v:ℕ} (cap:K1_14_4.seedDegree f≤v) (small:(2*f.natDegree-1)*v<p)
    (roots:∀γ∈S,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    S.card≤price f.natDegree v := by
  classical
  by_cases zero:f.natDegree=0
  · have unit:=JointOwnership.zero_grade_unit prim zero
    have empty:S=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have nu:IsUnit ((f.map (graphEval (M.label z))).eval (atX (F.scalar z))):=
        (unit.map (mapRingHom (graphEval (M.label z)))).map (evalRingHom (atX (F.scalar z)))
      exact nu.ne_zero (roots z hz)
    simp [empty]
  have all:∀i,(f.coeff i).totalDegree≤v := (K1_14_4.seedDegree_le_iff ..).mp cap
  have axis (j:Fin 2):KoalaRect.axisDegree f j≤v:=
    (KoalaRect.axisDegree_le_iff ..).mpr fun i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (all i)
  have actual:=NearMarked92.count64_80 F sub hi (Nat.pos_of_ne_zero zero) sep (max 3 f.natDegree) v v v
    (le_max_left ..) (max_lt (by decide) grade) (le_max_right ..) all (axis 0) (axis 1)
    ((Nat.mul_le_mul_left _ (axis 0)).trans_lt small) roots
  exact actual.trans (by
    rw [price,if_neg zero]
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul_left _ (min_le_left _ _))

end
end Research6969.JointMarked92
end Z6969Source0438

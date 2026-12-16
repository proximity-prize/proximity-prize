import ProximityPrize.SubmissionLower.R6966ProofRawPhysicalDegree

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open scoped Polynomial
noncomputable section

open K1_14_1_6 (sx sy sv seedC shiftedY physical_x physical_y physical_v physical_seed)
open K1_14_1_2 (evalThree evalThree_ext)

private def tag (u : ℕ) : Source →+* SeedField[X][X][X] :=
  (RawPhysicalDegree.encode u 0).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom
      (algebraMap SeedPoly SeedField))))

private def AtLeast (u m : ℕ) (P : Source) : Prop := Polynomial.X^m ∣ tag u P

private theorem atLeast_iff (u m : ℕ) (P : Source) :
    AtLeast u m P ↔ ∀ a i j : ℕ, a + u*i < m → ((P.coeff j).coeff i).coeff a = 0 := by
  have inj : Function.Injective (algebraMap SeedPoly SeedField) :=
    IsFractionRing.injective SeedPoly SeedField
  rw [AtLeast, X_pow_dvd_iff]
  constructor
  · intro h a i j lt
    have z := congrArg (fun f : SeedField[X][X] => (f.coeff j).coeff i) (h (a+u*i) lt)
    apply inj
    simpa only [tag, RingHom.comp_apply, RawPhysicalDegree.coeff_encode, zero_mul, add_zero,
      ite_eq_left (show u*i ≤ a+u*i by omega), Nat.add_sub_cancel, coe_mapRingHom,
      coeff_map, coeff_zero, map_zero] using z
  · intro h n lt
    ext j i
    simp only [tag, RingHom.comp_apply, RawPhysicalDegree.coeff_encode, zero_mul, add_zero,
      coe_mapRingHom, coeff_map, coeff_zero]
    split
    · rw [h _ i j (by omega), map_zero]
    · rfl

private theorem atLeast_node (m : ℕ) (P : Source) :
    AtLeast 2 m P ↔ ∀ a i j e, a + 2*i < m → coeffAt P j i a e = 0 := by
  rw [atLeast_iff]
  constructor
  · intro h a i j e l
    rw [coeffAt, h _ _ _ l, AddMonoidAlgebra.coeff_zero]; rfl
  · intro h a i j l
    apply MvPolynomial.ext
    intro e
    rw [AddMonoidAlgebra.coeff_zero]
    exact h a i j e l

private theorem split_X {R : Type*} [CommRing R] [IsDomain R] (m : ℕ) (F Q : R[X])
    (h : Polynomial.X^m ∣ F*Q) : ∃ i j : ℕ, i+j=m ∧ Polynomial.X^i ∣ F ∧ Polynomial.X^j ∣ Q := by
  induction m generalizing F with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ m ih =>
    by_cases hf : Polynomial.X ∣ F
    · obtain ⟨B,rfl⟩ := hf
      rw [pow_succ', mul_assoc, mul_dvd_mul_iff_left X_ne_zero] at h
      obtain ⟨i,j,eq,f,q⟩ := ih B h
      exact ⟨i+1,j,by omega,by rw [pow_succ']; exact mul_dvd_mul_left _ f,q⟩
    · exact ⟨0,m+1,by omega,by simp,prime_X.pow_dvd_of_dvd_mul_left _ hf h⟩

private theorem zeroOrd (u : ℕ) (P : Source) : AtLeast u 0 P := by
  simp [AtLeast]

private theorem prodOrd {u i j : ℕ} {F Q : Source}
    (hf : AtLeast u i F) (hq : AtLeast u j Q) : AtLeast u (i+j) (F*Q) := by
  rw [AtLeast,pow_add,map_mul]
  exact mul_dvd_mul hf hq

private theorem leftOrd {u i : ℕ} {F : Source} (Q : Source)
    (hf : AtLeast u i F) : AtLeast u i (Q*F) := by
  rw [AtLeast,map_mul]
  exact dvd_mul_of_dvd_right hf _

private theorem addOrd {u i : ℕ} {F Q : Source}
    (hf : AtLeast u i F) (hq : AtLeast u i Q) : AtLeast u i (F+Q) := by
  rw [AtLeast,map_add]
  exact dvd_add hf hq

private theorem powOrd {F : Source} (h : AtLeast 1 1 F) (n : ℕ) :
    AtLeast 1 n (F^n) := by
  induction n with
  | zero => exact zeroOrd _ _
  | succ n hn => rw [pow_succ]; exact prodOrd hn h

private theorem ordHom (φ : Source →+* Source)
    (hx : AtLeast 1 1 (φ sx)) (hy : AtLeast 1 1 (φ sy))
    {m : ℕ} {F : Source} (h : AtLeast 1 m F) : AtLeast 1 m (φ F) := by
  let M : Submodule L Source := {
    carrier := {P | AtLeast 1 m (φ P)}
    zero_mem' := by change AtLeast _ _ _; simp [AtLeast]
    add_mem' := by
      intro P Q hp hq
      change AtLeast 1 m (φ (P+Q))
      rw [map_add]
      exact addOrd hp hq
    smul_mem' := by
      intro c P hp
      change AtLeast 1 m (φ (c • P))
      rw [Algebra.smul_def,map_mul]
      exact leftOrd _ hp }
  apply K1_14_1_6.mem_of_monomials M F
  intro j i a e ne
  have le : m ≤ a+i := by
    by_contra! lt
    have z := (atLeast_iff 1 m F).mp h a i j (by omega)
    exact ne (by rw [coeffAt,z,AddMonoidAlgebra.coeff_zero]; rfl)
  rw [← K1_14_1_6.product_eq_monomial]
  change AtLeast 1 m (φ _)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,mul_assoc _ (_^a) (_^i),mul_comm]
  apply leftOrd
  apply leftOrd
  exact dvd_trans (pow_dvd_pow _ le) (prodOrd (powOrd hx a) (powOrd hy i))

private theorem sx_ord : AtLeast 1 1 sx := by
  rw [atLeast_iff]
  intro a i j lt
  obtain ⟨rfl,rfl⟩ : a=0 ∧ i=0 := by omega
  by_cases e : j=0
  · subst j; simp [sx]
  · simp [sx,coeff_C,e]

private theorem sy_ord : AtLeast 1 1 sy := by
  rw [atLeast_iff]
  intro a i j lt
  obtain ⟨rfl,rfl⟩ : a=0 ∧ i=0 := by omega
  by_cases e : j=0
  · subst j; simp [sy]
  · simp [sy,coeff_C,e]


private def specialize (z : Fin 2 → L) : SeedPoly →+* SeedPoly :=
  MvPolynomial.C.comp (MvPolynomial.eval z)

private def unshear (z : Fin 2 → L) : Source →+* Source :=
  evalThree (seedC.comp (specialize z)) sx (sy - sx*sv) sv

private theorem unshear_seed (z : Fin 2 → L) (p : SeedPoly) :
    unshear z (seedC p) = seedC (specialize z p) :=
  K1_14_1_2.evalThree_const _ _ _ _ _

private theorem unshear_x (z : Fin 2 → L) : unshear z sx = sx :=
  K1_14_1_2.evalThree_X _ _ _ _

private theorem unshear_y (z : Fin 2 → L) : unshear z sy = sy - sx*sv :=
  K1_14_1_2.evalThree_Y _ _ _ _

private theorem unshear_v (z : Fin 2 → L) : unshear z sv = sv :=
  K1_14_1_2.evalThree_V _ _ _ _

private theorem unshear_c (z : Fin 2 → L) (c : L) :
    unshear z (algebraMap L Source c) = algebraMap L Source c := by
  change unshear z (seedC (MvPolynomial.C c)) = seedC (MvPolynomial.C c)
  rw [unshear_seed]
  simp [specialize]

/-- A seed specialization followed by ordinary translation, with no slope shear. -/
private def translateBase (x r : L) (z : Fin 2 → L) :
    SeedPoly[X][X] →+* SeedPoly[X][X] :=
  eval₂RingHom (C.comp (eval₂RingHom (C.comp (specialize z)) (Polynomial.X + C (MvPolynomial.C x))))
    (Polynomial.X + C (C (MvPolynomial.C r)))

private theorem unshift (x r : L) (z : Fin 2 → L) (P : Source) :
    unshear z (atPhysical x r P) = P.map (translateBase x r z) := by
  have eq : (unshear z).comp (atPhysical x r).toRingHom =
      mapRingHom (translateBase x r z) := by
    apply evalThree_ext
    · intro p
      change unshear z (atPhysical x r (seedC p)) = _
      rw [physical_seed,unshear_seed]
      simp [translateBase,seedC]
    · change unshear z (atPhysical x r sx) = _
      rw [physical_x,map_add,unshear_x,unshear_c]
      simp only [coe_mapRingHom,map_C,translateBase,coe_eval₂RingHom,eval₂_C,
        RingHom.comp_apply,eval₂_X,map_add]
      rfl
    · change unshear z (atPhysical x r sy) = _
      rw [physical_y,map_add,unshear_c,shiftedY,map_add,map_mul,unshear_x,
        unshear_y,unshear_v,sub_add_cancel]
      simp only [coe_mapRingHom,map_C,translateBase,coe_eval₂RingHom,eval₂_X,map_add]
      rfl
    · change unshear z (atPhysical x r sv) = _
      rw [physical_v,unshear_v]
      exact (map_X _).symm
  exact DFunLike.congr_fun eq P

private theorem reshift (x r : L) (z : Fin 2 → L) (p : SeedPoly[X][X]) :
    atPhysical 0 0 (C (translateBase x r z p)) =
      atPhysical x r (C (p.map (mapRingHom (specialize z)))) := by
  have eq : (atPhysical 0 0).toRingHom.comp (C.comp (translateBase x r z)) =
      (atPhysical x r).toRingHom.comp (C.comp (mapRingHom (mapRingHom (specialize z)))) := by
    apply Polynomial.ringHom_ext
    · intro q
      suffices e : (((atPhysical 0 0).toRingHom.comp (C.comp (translateBase x r z))).comp C) =
          (((atPhysical x r).toRingHom.comp (C.comp (mapRingHom (mapRingHom (specialize z))))).comp C)
        from DFunLike.congr_fun e q
      apply Polynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          translateBase,coe_eval₂RingHom,eval₂_C,coe_mapRingHom,map_C]
        exact (physical_seed 0 0 (specialize z s)).trans (physical_seed x r (specialize z s)).symm
      · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          translateBase,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_mapRingHom,map_C,map_X,map_add]
        change atPhysical 0 0 sx + atPhysical 0 0 (seedC (MvPolynomial.C x)) =
          atPhysical x r sx
        rw [physical_x,physical_x,physical_seed,map_zero,add_zero]
        rfl
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        translateBase,coe_eval₂RingHom,eval₂_X,coe_mapRingHom,map_X,map_add]
      change atPhysical 0 0 sy + atPhysical 0 0 (seedC (MvPolynomial.C r)) =
        atPhysical x r sy
      rw [physical_y,physical_y,physical_seed,map_zero,add_zero]
      rfl
  exact DFunLike.congr_fun eq p


/-- Removing the shear costs at most half the weighted order. Any velocity
coefficient, after any constant specialization of the seeds, retains this
ordinary order. Squaring then suffices to recover the full weighted order. -/
private theorem coeff_square (F : Source) (b : ℕ) (x r : L) (z : Fin 2 → L)
    {m : ℕ} (h : AtLeast 2 m (atPhysical x r F)) :
    AtLeast 2 m (atPhysical x r
      (C (((F.coeff b).map (mapRingHom (specialize z))) ^ 2))) := by
  let n := (m+1)/2
  have half : AtLeast 1 n (atPhysical x r F) := by
    rw [atLeast_iff] at h ⊢
    intro a i j lt
    exact h a i j (by dsimp [n] at lt; omega)
  have neg : AtLeast 1 1 (unshear z sy) := by
    rw [unshear_y,sub_eq_add_neg,← mul_neg]
    exact addOrd sy_ord (by rw [mul_comm]; exact leftOrd _ sx_ord)
  have pulled := ordHom (unshear z) (by rw [unshear_x]; exact sx_ord) neg half
  rw [unshift] at pulled
  have picked : AtLeast 1 n (C (translateBase x r z (F.coeff b))) := by
    rw [atLeast_iff] at pulled ⊢
    intro a i j lt
    rcases eq_or_ne j 0 with rfl|ne
    · have t := pulled a i b lt
      simpa only [coeff_C_zero, coeff_map,coe_mapRingHom] using t
    · simp [coeff_C,ne]
  have pos : AtLeast 1 1 (atPhysical 0 0 sy) := by
    rw [physical_y,map_zero,add_zero,shiftedY]
    exact addOrd sy_ord (by rw [mul_comm]; exact leftOrd _ sx_ord)
  have push := ordHom (atPhysical 0 0).toRingHom
    (by change AtLeast 1 1 (atPhysical 0 0 sx); rw [physical_x,map_zero,add_zero]; exact sx_ord)
    pos picked
  change AtLeast 1 n (atPhysical 0 0 _) at push
  rw [reshift] at push
  have sq := prodOrd push push
  rw [map_pow,map_pow,pow_two,atLeast_iff]
  rw [atLeast_iff] at sq
  intro a i j lt
  exact sq a i j (by dsimp [n]; omega)

/-- Coefficient replacement preserves the physical-node contact of a product,
even for zero factors and arbitrarily specialized seeds. -/
theorem preserve_node (F Q : Source) (b : ℕ) (x r : L) (z : Fin 2 → L) (U : L[X]) (m : ℕ)
    (ok : ∀ a i j e, a + 2*i < m → coeffAt (atPhysical x r (F*Q)) j i a e = 0) :
    ∀ a i j e, a + 2*i < m → coeffAt (atPhysical x r
      (K1_14_1.jetConstant (U.map MvPolynomial.C) *
        Polynomial.C (((F.coeff b).map (Polynomial.mapRingHom
          (MvPolynomial.C.comp (MvPolynomial.eval z)))) ^ 2) * Q)) j i a e = 0 := by
  rw [← atLeast_node] at ok ⊢
  rw [AtLeast,map_mul,map_mul] at ok
  obtain ⟨u,v,rfl,f,q⟩ := split_X m _ _ ok
  rw [map_mul,map_mul]
  exact prodOrd (leftOrd _ (coeff_square F b x r z f)) q

end
end Research6966.TopSlope


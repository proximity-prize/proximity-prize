import ProximityPrize.SubmissionLower.Cross90
/-! An exceptional linear-seed resultant is tested over the head field.
The seed rank is five and the top rank is between one and four. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6990
open Koala6987 K1_13 K1_13_4 MvPolynomial
open Elim (sd asPoly jetWeight res)
open scoped Polynomial BigOperators

private theorem coeffTotal (F:R) (i:ℕ) :
    ((asPoly F).coeff i).totalDegree ≤ F.weightedTotalDegree (jetWeight (1:SeedVar → ℕ)) := by
  rw [←weightedTotalDegree_one]
  apply Finset.sup_le
  intro a ha
  have hs : a.optionElim i ∈ F.support := by
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    simpa only [asPoly, MvPolynomial.optionEquivLeft_coeff_coeff] using ha
  have h := MvPolynomial.le_weightedTotalDegree (jetWeight (1:SeedVar → ℕ)) hs
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul] at h
  simpa only [jetWeight, Option.elim_none, Option.elim_some, smul_zero, zero_add,
    Finsupp.some_optionElim, Finsupp.weight_apply] using h

private theorem asUp (f:GenericRow) :
    asPoly (up f) = (asPoly f).map (rename some).toRingHom := by
  unfold asPoly
  induction f using MvPolynomial.induction_on with
  | C c => simp [up]
  | add f g hf hg => rw [map_add,map_add,map_add,Polynomial.map_add,hf,hg]
  | mul_X f j ih =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,ih]
    congr 1
    cases j <;> simp [up,ρ]

private theorem asSome (p:Lower) : asPoly (rename some p) = Polynomial.C p := by
  unfold asPoly
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f j ih => rw [map_mul,map_mul,map_mul,ih,rename_X,optionEquivLeft_X_some]

abbrev T := FractionRing Lower
abbrev liftT := algebraMap Lower T
abbrev fieldPoly (H:GenericRow) := (asPoly H).map liftT

private theorem liftIrr (H:GenericRow) (hi:Irreducible H) (ht:0<sd H) :
    Irreducible (fieldPoly H) := by
  have hp : Irreducible (asPoly H) :=
    (MulEquiv.irreducible_iff (optionEquivLeft GenericX (Fin 3))).mpr hi
  have prim := hp.isPrimitive (by simpa [asPoly,sd] using ht.ne')
  exact prim.irreducible_iff_irreducible_map_fraction_map.mp hp

private theorem fieldShape (H:GenericRow) : (fieldPoly H).natDegree=sd H := by
  unfold fieldPoly
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective Lower T)]
  simp [asPoly,sd]

abbrev onHead (H:GenericRow) : GenericRow →+* AdjoinRoot (fieldPoly H) :=
  (AdjoinRoot.mk (fieldPoly H)).comp
    ((Polynomial.mapRingHom liftT).comp (optionEquivLeft GenericX (Fin 3)).toRingEquiv.toRingHom)

private theorem mapSeed (f H:GenericRow) :
    (asPoly (up f)).map (onHead H) =
      (fieldPoly f).map (algebraMap T (AdjoinRoot (fieldPoly H))) := by
  change (asPoly (up f)).map (onHead H) =
      ((asPoly f).map liftT).map (algebraMap T (AdjoinRoot (fieldPoly H)))
  rw [asUp,Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change AdjoinRoot.mk (fieldPoly H) ((asPoly (rename some p)).map liftT) = _
  rw [asSome,Polynomial.map_C]
  rfl

private theorem notSmall (H:GenericRow) (hi:Irreducible H) (ht:0<sd H)
    (b:4<H.totalDegree) (p:GenericRow) (hb:p.totalDegree≤4)
    (hp:onHead H p=0):p=0:=by
  by_contra hn
  have hd : (fieldPoly H) ∣ fieldPoly p := AdjoinRoot.mk_eq_zero.mp hp
  let e:=optionEquivLeft GenericX (Fin 3)
  have ih : Irreducible (asPoly H) := (MulEquiv.irreducible_iff e).mpr hi
  have prim := ih.isPrimitive (by simpa [asPoly,sd] using ht.ne')
  obtain ⟨a,ha⟩:=prim.dvd_of_fraction_map_dvd_fraction_map hd
  have dvd:H∣p:=by
    refine ⟨e.symm a,e.injective ?_⟩
    change e p=e H*a at ha
    simpa only [map_mul,e.apply_symm_apply] using ha
  have le:=weightedTotalDegree_le_of_dvd 1 dvd hn
  rw [weightedTotalDegree_one,weightedTotalDegree_one] at le
  omega

theorem five (H f:GenericRow) (hi:Irreducible H) (ht:0<sd H) (small:sd H≤4)
    (big:4<H.totalDegree) (fi:Irreducible f) (sz:sd f=5) (G:R)
    (bd:sd G≤5) (rel:IsRelPrime (up f) G)
    (bf:(up f).weightedTotalDegree (jetWeight (1:SeedVar → ℕ))≤2)
    (bg:G.weightedTotalDegree (jetWeight (1:SeedVar → ℕ))≤2) :
    ¬H ∣ res (up f) G := by
  classical
  have lifted := liftIrr H hi ht
  letI : Fact (Irreducible (fieldPoly H)) := ⟨lifted⟩
  have deg : sd (up f)=5 := (up_deg f none).trans sz
  have df : (asPoly (up f)).natDegree=5 := by simpa [asPoly,sd] using deg
  have dg : (asPoly G).natDegree=sd G := by simp [asPoly,sd]
  have key : Irreducible ((asPoly (up f)).map (onHead H)) := by
    rw [mapSeed]
    apply coprimeExtension _ (liftIrr f fi (by omega))
    rw [fieldShape,sz,(AdjoinRoot.powerBasis lifted.ne_zero).finrank]
    change Nat.Coprime 5 (fieldPoly H).natDegree
    rw [fieldShape]
    interval_cases sd H <;> decide
  have ir := up_irr f fi
  let e:=optionEquivLeft GenericX SeedVar
  have pf : Prime (asPoly (up f)) := ((MulEquiv.irreducible_iff e).mpr ir).prime
  have nd:¬asPoly (up f)∣asPoly G:=by
    rintro ⟨a,ha⟩
    apply ir.isRelPrime_iff_not_dvd.mp rel
    refine ⟨e.symm a,e.injective ?_⟩
    change e G=e (up f)*a at ha
    simpa only [map_mul,e.apply_symm_apply] using ha
  have ng : asPoly G ≠ 0 := fun h => nd (h.symm ▸ dvd_zero _)
  have fcap (i:ℕ) : ((asPoly (up f)).coeff i).totalDegree ≤ 2 := (coeffTotal _ i).trans bf
  have gcap (i:ℕ) : ((asPoly G).coeff i).totalDegree ≤ 2 := (coeffTotal _ i).trans bg
  have fl : (asPoly (up f)).leadingCoeff.totalDegree ≤ 2 :=
    by rw [←Polynomial.coeff_natDegree];apply fcap
  have gl : (asPoly G).leadingCoeff.totalDegree ≤ 2 :=
    by rw [←Polynomial.coeff_natDegree];apply gcap
  have ne : onHead H (res (up f) G) ≠ 0 := by
    unfold res
    rw [deg,←df,←dg]
    refine minorTest _ _ _ pf nd (by omega) (by omega) ?_ ?_ key ?_
    · exact fun hz => Polynomial.leadingCoeff_ne_zero.mpr pf.ne_zero
        (notSmall H hi ht big _ (fl.trans (by decide)) hz)
    · exact fun hz => Polynomial.leadingCoeff_ne_zero.mpr ng
        (notSmall H hi ht big _ (gl.trans (by decide)) hz)
    intro i
    apply notSmall H hi ht big
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (gcap i) fl)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (fcap i) gl)
  rintro ⟨u,hu⟩
  apply ne
  have vanish : onHead H H = 0 := AdjoinRoot.mk_self
  rw [hu,map_mul,vanish,zero_mul]

end Koala6990
end

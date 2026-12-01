import ProximityPrize.SubmissionLower.R6966ProofAffineMarkRows
import ProximityPrize.SubmissionLower.R6966ProofNativeGraphExceptional
import ProximityPrize.SubmissionLower.R6960RescueGeometryBills
import ProximityPrize.SubmissionLower.R6966ProofWordSurfacePrice
import ProximityPrize.SubmissionLower.R6966ProofWordUnconstrainedPrice
set_option Elab.async false

-- merged module R6966ProofNativeAffineRows
section Merged_R6966ProofNativeAffineRows

set_option Elab.async false

namespace Research6966.NativeAffineRows
open Polynomial Finset
open K1 (K I p)
open K1_14 (L FX Seeds Equation atX jetAt graphEval liftPoly seedEmbedding)
open K1_14_3 (SeedField Surface ProjectedProduct)
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open scoped Polynomial Differential Classical
attribute [local instance] GenericPhysicalCentre.physical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 18

abbrev leading {G : Pade.Row SeedField} (N : Native G) := (den N).coeff 0
abbrev linear {G : Pade.Row SeedField} (N : Native G) := (rhs N).coeff 1
abbrev constant {G : Pade.Row SeedField} (N : Native G) := (rhs N).coeff 0

theorem den_eq {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (affine : G.graphDegree = 1) : den N = C (leading N) := by
  have cap := (NativeGraphMarks.equation_degrees N gp).1
  change (den N).natDegree ≤ G.graphDegree-1 at cap
  exact eq_C_of_natDegree_eq_zero (by omega)

theorem rhs_eq {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (affine : G.graphDegree = 1) : rhs N = C (linear N)*Polynomial.X+C (constant N) := by
  apply Polynomial.eq_X_add_C_of_natDegree_le_one
  have cap := (NativeGraphMarks.equation_degrees N gp).2
  rwa [affine] at cap

def seedPoint (z : K) : Fin 2 → FX := ![seedEmbedding z, seedEmbedding z^p]

private theorem constant_power {R : Type*} [Field R] [Differential R]
    (x : R) (fixed : Differential.deriv x = 0) (n : ℕ) :
    Differential.deriv (x^n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Derivation.leibniz, fixed, ih, smul_zero, smul_zero, add_zero]

private theorem constant_pair {R : Type*} [Field R] [Differential R] (x : R) (n : ℕ)
    (hx : Differential.deriv x = 0) (i : Fin 2) :
    Differential.deriv ((![x,x^n] : Fin 2 → R) i) = 0 := by
  fin_cases i
  · exact hx
  · exact constant_power _ hx _

private theorem fixed (z : K) (j : Fin 2) : Differential.deriv (seedPoint z j) = 0 := by
  apply constant_pair (seedEmbedding z) p _ j
  change Differential.deriv (algebraMap L[X] FX (C (algebraMap K L z))) = 0
  rw [GenericPhysicalCentre.physical_poly, derivative_C, map_zero]

theorem label_inj {u deleted maxHeight} (M : P1.ModelAt maxHeight u deleted) :
    Function.Injective M.label := by
  intro x y same
  exact sub_left_injective (b := M.shift) same

def val {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ : Finset K}
    (F : P1.FamilyAt a M Γ) (z : K) (Q : Equation) : FX :=
  Q.eval₂ (graphEval (M.label z)) (atX (F.scalar z))

def bad {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ : Finset K}
    (F : P1.FamilyAt a M Γ) (T : Finset K) {G : Pade.Row SeedField} (N : Native G) : Finset K :=
  T.filter (fun z => val F z (den N) = 0)

def good {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ : Finset K}
    (F : P1.FamilyAt a M Γ) (T : Finset K) {G : Pade.Row SeedField} (N : Native G) : Finset K :=
  T \ bad F T N

theorem good_subset {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {G : Pade.Row SeedField} (N : Native G) : good F T N ⊆ T :=
  sdiff_subset

theorem sizes {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {G : Pade.Row SeedField} (N : Native G) :
    (good F T N).card+(bad F T N).card = T.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

def Owned {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ : Finset K}
    (F : P1.FamilyAt a M Γ) (T : Finset K) (parents : Finset Surface) {G : Pade.Row SeedField}
    (N : Native G) : Prop :=
  ∀ z ∈ T, ∃ q ∈ parents, N.poly ∈ q.asIdeal ∧
    ∀ P ∈ q.asIdeal, jetAt P (M.label z) (F.scalar z) = 0

private theorem law {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {parents : Finset Surface} {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (owners : Owned F T parents N) (z : K) (mem : z ∈ T) :
    val F z (den N)*atX (F.scalar z).derivative = val F z (rhs N) := by
  obtain ⟨q, _, own, mark⟩ := owners z mem
  exact NativeGraphMarks.mark_law N gp own mark

theorem fee {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {parents : Finset Surface} {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (affine : G.graphDegree = 1) (width : Fin 2 → ℕ)
    (axes : ∀ j i z, ((N.poly.coeff j).coeff i).degreeOf z ≤ width z)
    (small : width 0 < p) (owners : Owned F T parents N) :
    (bad F T N).card ≤ width 0+p*width 1 := by
  have count := NativeGraphExceptional.singular_count N gp width axes (by simpa [affine] using small)
    (bad F T N) M.label (label_inj M).injOn (fun z => atX (F.scalar z))
    (fun z mem => (mem_filter.mp mem).2) (by
      intro z mem
      obtain ⟨ht, hz⟩ := mem_filter.mp mem
      have eq := law F N gp owners z ht
      change val F z (den N) = 0 at hz
      rw [hz, zero_mul] at eq
      exact eq.symm)
  simpa only [affine, show 2*1-1=1 by decide, one_mul] using count

def point {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ : Finset K}
    (F : P1.FamilyAt a M Γ) (z : K) : Fin 3 → FX :=
  Fin.cons (atX (F.scalar z)) (seedPoint (M.label z))

private abbrev scalar := algebraMap L FX

def equation {u deleted maxHeight} (M : P1.ModelAt maxHeight u deleted)
    {G : Pade.Row SeedField} (N : Native G) (d : ℕ) (i : I) : Equation :=
  AffineMarkRows.row (leading N) (linear N) (constant N) d
    (algebraMap L[X] FX Polynomial.X) (scalar (algebraMap K L (K1.node i)))
    (scalar (algebraMap K L (M.word i)))

def rows {u deleted maxHeight} (M : P1.ModelAt maxHeight u deleted)
    {G : Pade.Row SeedField} (N : Native G) (d : ℕ) (i : I) : MvPolynomial (Fin 3) FX :=
  OdeSurfaceBridge.coordinates (equation M N d i)

theorem seed_cap {G : Pade.Row SeedField} (N : Native G) (width : Fin 2 → ℕ)
    (axes : ∀ j i z, ((N.poly.coeff j).coeff i).degreeOf z ≤ width z) (z : Fin 2) :
    (leading N) ∈ MvPolynomial.restrictWeightAtMost (Pi.single z 1) (width z) ∧
    (linear N) ∈ MvPolynomial.restrictWeightAtMost (Pi.single z 1) (width z) ∧
    (constant N) ∈ MvPolynomial.restrictWeightAtMost (Pi.single z 1) (width z) := by
  simp only [MvPolynomial.mem_restrictWeightAtMost, Finsupp.weight_single_one_apply,
    ← MvPolynomial.degreeOf_le_iff]
  exact ⟨axes 1 0 z, by simpa [linear, rhs, coeff_neg] using axes 0 1 z,
    by simpa [constant, rhs, coeff_neg] using axes 0 0 z⟩


theorem nodal_count_hypotheses {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) (sub : T ⊆ Γ) {parents : Finset Surface} {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (affine : G.graphDegree = 1)
    (d : ℕ) (physical : (131071 : ℤ)+M.overhead ≤ d) (dp : d < p)
    (owners : Owned F T parents N) :
    (∀ z : ↥(good F T N), a ≤ (WordSurfaceMarks.hits (point F z.val) (rows M N d)).card) ∧
    (∀ (x y : ↥(good F T N)), x ≠ y →
      ((WordSurfaceMarks.hits (point F x.val) (rows M N d)) ∩
        (WordSurfaceMarks.hits (point F y.val) (rows M N d))).card ≤ d) := by
  classical
  let S := good F T N
  let words (z : ↥S) := liftPoly (F.scalar z.val)
  let nodes (i : I) : FX := scalar (algebraMap K L (K1.node i))
  let recv (i : I) : FX := scalar (algebraMap K L (M.word i))
  have marks (z : ↥S) := F.mark z.val (sub (good_subset F N z.property))
  have degree (z : ↥S) : (words z).natDegree ≤ d := by
    change ((F.scalar z.val).map (algebraMap K L)).natDegree ≤ d
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (marks z).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar z.val).natDegree : ℤ) ≤ 131071+M.overhead at bound
      omega
  have unique : Function.Injective words := fun x z eq => Subtype.ext (F.distinct
    (sub (good_subset F N x.property)) (sub (good_subset F N z.property))
    ((map_injective _ (algebraMap K L).injective) eq))
  have detect (z : ↥S) (i : I) :
      MvPolynomial.eval (point F z.val) (rows M N d i) = 0 ↔ ((words z).map scalar).eval (nodes i) = recv i := by
    rw [show MvPolynomial.eval (point F z.val) (rows M N d i) =
      NonlinearMarkRows.evaluate (seedPoint (M.label z.val)) (atX (F.scalar z.val)) (equation M N d i)
        from OdeSurfaceBridge.read ..]
    have den0 := den_eq N gp affine
    have rhs1 := rhs_eq N gp affine
    have nz : val F z.val (den N) ≠ 0 := fun zero =>
      (mem_sdiff.mp z.property).2 (mem_filter.mpr ⟨good_subset F N z.property, zero⟩)
    have eq := law F N gp owners z.val (good_subset F N z.property)
    unfold val at nz eq
    rw [den0, eval₂_C] at nz eq
    rw [rhs1, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at eq
    change MvPolynomial.eval (seedPoint (M.label z.val)) (leading N) ≠ 0 at nz
    have law' : MvPolynomial.eval (seedPoint (M.label z.val)) (leading N)*
        algebraMap L[X] FX (words z).derivative =
      MvPolynomial.eval (seedPoint (M.label z.val)) (linear N)*atX (F.scalar z.val)+
        MvPolynomial.eval (seedPoint (M.label z.val)) (constant N) := by
      simpa only [words, liftPoly, derivative_map, atX, graphEval, seedPoint] using eq
    exact AffineMarkRows.detects _ (fixed (M.label z.val)) _ _ _ (words z) d (degree z)
      (fun j hj => K1_14_2_4_2.factorial_ne_zero (hj.trans_lt dp)) _ _ law' nz
  refine ⟨?_, WordSurfacePrice.word_overlap (fun z : ↥S => point F z.val) (rows M N d) nodes
    (scalar.injective.comp ((algebraMap K L).injective.comp ProximityPrize.Benchmark.IRSProfile.domain.injective))
    recv (fun z => (words z).map scalar) ((map_injective _ scalar.injective).comp unique) d
    (fun z => natDegree_map_le.trans (degree z)) detect⟩
  intro z
  exact (marks z).bad.agreement.trans (card_le_card (fun i hi => WordSurfaceMarks.hit.mpr
    ((detect z i).mpr ((Polynomial.eval_map_apply scalar _).trans
      (congrArg scalar ((Polynomial.eval_map_apply (algebraMap K L) _).trans
        (congrArg (algebraMap K L) ((marks z).scalar_hits i hi))))))))

end
end Research6966.NativeAffineRows

end Merged_R6966ProofNativeAffineRows

-- merged module R6966ProofNativeAffineLedger
section Merged_R6966ProofNativeAffineLedger

set_option Elab.async false

namespace Research6966.NativeAffineLedger
open WordSurfacePrice (side)
set_option maxHeartbeats 300000

/-- Turn a scaled word count into its integer fee and rounded-down regular price. -/
theorem floor {marks fee scale bill : ℕ} (pos : 0 < scale)
    (count : marks*scale ≤ fee*scale+bill) : marks ≤ fee+bill/scale := by
  have h : (marks-fee)*scale ≤ bill := by rw [Nat.sub_mul]; omega
  have q := (Nat.le_div_iff_mul_le pos).mpr h
  omega

theorem side_mono {n a d h H : ℕ} (hh : h ≤ H) : side n a d h ≤ side n a d H :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _

theorem side_one {n a d : ℕ} (gap : d < a) (an : a ≤ n) : side n a d 1 = n-d := by
  unfold side
  rw [Nat.mul_one]
  omega

theorem side_ratio {n a d h : ℕ} (gap : d < a) (an : a ≤ n) :
    side n a d h ≤ max 1 h*(n-d) := by
  have hm : 1 ≤ max 1 h := le_max_left _ _
  have h1 : a-d ≤ (a-d)*max 1 h := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a-d) hm
  calc
    side n a d h ≤ side n a d (max 1 h) := side_mono (le_max_right _ _)
    _ ≤ (n-a)*max 1 h+(a-d)*max 1 h := Nat.add_le_add_left h1 _
    _ = max 1 h*(n-d) := by rw [← Nat.add_mul, show n-a+(a-d)=n-d by omega, Nat.mul_comm]

/-- The three-coordinate affine ledger accepts both the degree-six box
price and the degree-three common-total-degree price. -/
theorem three_floor {n a d marks fee c h₀ h₁ : ℕ} (gap : d < a) (an : a ≤ n)
    (count : marks*(a-d)^3 ≤ fee*(a-d)^3+c*side n a d 1*side n a d h₀*side n a d h₁) :
    marks ≤ fee+(c*max 1 h₀*max 1 h₁*(n-d)^3)/(a-d)^3 := by
  apply floor (pow_pos (by omega) 3)
  refine count.trans (Nat.add_le_add_left ?_ _)
  rw [side_one gap an]
  calc
    c*(n-d)*side n a d h₀*side n a d h₁ ≤
        c*(n-d)*(max 1 h₀*(n-d))*(max 1 h₁*(n-d)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (side_ratio gap an)) (side_ratio gap an)
    _ = _ := by ring



/-- The projected ledger keeps the individual side lengths. This variant
permits the width-zero padding used by the numerical ledger. -/
theorem projected_floor {n a d marks fee g v₀ v₁ h₀ h₁ : ℕ} (gap : d < a)
    (count : marks*(a-d)^2 ≤ fee*(a-d)^2+2*
      (g*side n a d h₀*side n a d h₁+v₀*side n a d 1*side n a d h₁+v₁*side n a d 1*side n a d h₀)) :
    marks ≤ fee+2*
      (g*side n a d (max 1 h₀)*side n a d (max 1 h₁)+
        v₀*side n a d 1*side n a d (max 1 h₁)+v₁*side n a d 1*side n a d (max 1 h₀))/(a-d)^2 := by
  apply floor (pow_pos (by omega) 2)
  have z : side n a d h₀ ≤ side n a d (max 1 h₀) := side_mono (le_max_right _ _)
  have o : side n a d h₁ ≤ side n a d (max 1 h₁) := side_mono (le_max_right _ _)
  exact count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ z) o) (Nat.mul_le_mul_left _ o))
    (Nat.mul_le_mul_left _ z))) _)

end Research6966.NativeAffineLedger

end Merged_R6966ProofNativeAffineLedger

-- merged module R6966ProofNativeAffineTariff
section Merged_R6966ProofNativeAffineTariff

set_option Elab.async false

namespace Research6966.NativeAffineTariff
open Polynomial Finset
open K1 (K I p)
open K1_14 (FX Seeds Equation jetAt seedEmbedding)
open K1_14_3 (SeedField Surface ProjectedProduct)
open PadeNativeQuotient (Native)
open NativeAffineRows
open scoped Polynomial Differential Classical
attribute [local instance] GenericPhysicalCentre.physical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 18

private abbrev side (a d : ℕ) := WordSurfacePrice.side (Fintype.card I) a d



private theorem add_fee {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {G : Pade.Row SeedField} (N : Native G) (k bill extra : ℕ)
    (reg : (good F T N).card*k ≤ bill) (exc : (bad F T N).card ≤ extra) :
    T.card*k ≤ extra*k+bill := by
  rw [← sizes F N, Nat.add_mul, Nat.add_comm (extra*k)]
  exact Nat.add_le_add reg (Nat.mul_le_mul_right k exc)

























































































































private theorem frobenius_total_count {E : Type*} [Field E] (q width : ℕ) (pos : 0 < q)
    (Q : MvPolynomial (Fin 2) E) (nonzero : Q ≠ 0)
    (total : Q ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) width) (small : width < q)
    (marks : Finset E) (roots : ∀ t ∈ marks, MvPolynomial.eval ![t,t^q] Q = 0) :
    marks.card ≤ q*width := by
  classical
  let P := K1_10.frobeniusGraph q Q
  have weight (e : Fin 2 →₀ ℕ) (he : e ∈ Q.support) : e 0+e 1 ≤ width := by
    have wt := MvPolynomial.mem_restrictWeightAtMost.mp total e he
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two] at wt
    exact wt
  have axis : Q.degreeOf 0 < q := by
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_le_iff.mpr ?_) small
    intro e he
    have := weight e he
    omega
  have nz : P ≠ 0 := K1_10.frobeniusGraph_ne_zero q pos Q nonzero axis
  have deg : P.natDegree ≤ q*width := by
    apply (MvPolynomial.natDegree_aeval_le_weightedTotalDegree_of_le (fun _ => q)
      (![Polynomial.X,Polynomial.X^q] : Fin 2 → Polynomial E) Q ?_).trans
    · apply Finset.sup_le
      intro e he
      rw [Finsupp.weight_eq_sum, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]
      rw [← Nat.add_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left q (weight e he)
    · intro i
      fin_cases i
      · change (Polynomial.X : Polynomial E).natDegree ≤ q
        rw [natDegree_X]; exact pos
      · change ((Polynomial.X : Polynomial E)^q).natDegree ≤ q
        rw [natDegree_pow, natDegree_X, mul_one]
  have count : marks.card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    apply (Polynomial.mem_roots nz).mpr
    have eval_eq :
        (Polynomial.evalRingHom t).comp (K1_10.frobeniusGraph (F := E) q).toRingHom =
          MvPolynomial.eval ![t,t^q] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [K1_10.frobeniusGraph]
      · intro i; fin_cases i <;> simp [K1_10.frobeniusGraph]
    exact ((RingHom.congr_fun eval_eq Q).trans (roots t ht))
  exact count.trans deg

private theorem total_fee {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (affine : G.graphDegree = 1) (width : ℕ)
    (total : leading N ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) width) (small : width < p) :
    (bad F T N).card ≤ p*width := by
  classical
  let embeddedLabel (z : K) := seedEmbedding (M.label z)
  have inj : Function.Injective embeddedLabel := seedEmbedding.injective.comp (label_inj M)
  have nonzero : leading N ≠ 0 := fun zero => NativeGraphExceptional.den_ne N gp
    (by rw [den_eq N gp affine, zero, map_zero])
  rw [← card_image_of_injective (bad F T N) inj]
  apply frobenius_total_count p width (by decide) (leading N) nonzero total small
  intro x hx
  obtain ⟨z, badz, rfl⟩ := mem_image.mp hx
  have root : NativeAffineRows.val F z (NativeGraphExceptional.den N) = 0 := (mem_filter.mp badz).2
  rw [den_eq N gp affine] at root
  unfold NativeAffineRows.val at root
  rw [eval₂_C] at root
  exact root

/-- A common total seed-degree ceiling gives the coefficient-three bound.
The singular denominator has at most `p * width` marked labels. -/
theorem price {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted} {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) (sub : T ⊆ Γ) {parents : Finset Surface} {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (affine : G.graphDegree = 1) (width : ℕ)
    (total : ∀ j i, (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) width)
    (small : width < p) (d : ℕ) (physical : (131071 : ℤ)+M.overhead ≤ d) (dp : d < p)
    (gap : d < a) (owners : Owned F T parents N) :
    T.card*(a-d)^3 ≤ p*width*(a-d)^3+3*side a d 1*(side a d (d*width))^2 := by
  classical
  let S := good F T N
  let W := MvPolynomial.restrictWeightAtMost (R := FX) (fun _ : Fin 2 => 1) width
  have hA : leading N ∈ W := total 1 0
  have hB : linear N ∈ W := by
    change (-N.poly.coeff 0).coeff 1 ∈ W
    rw [coeff_neg]; exact Submodule.neg_mem _ (total 0 1)
  have hC : constant N ∈ W := by
    change (-N.poly.coeff 0).coeff 0 ∈ W
    rw [coeff_neg]; exact Submodule.neg_mem _ (total 0 0)
  let P (z : ↥S) (j : Option (Fin 2)) : FX :=
    j.elim (K1_14.atX (F.scalar z.val)) (seedPoint (M.label z.val))
  let R (i : I) := (MvPolynomial.optionEquivLeft FX (Fin 2)).symm (equation M N d i)
  have bound (i : I) : R i ∈ MvPolynomial.restrictBidegree (Fin 2) FX 1 (d*width) := by
    apply MvPolynomial.mem_restrictBidegree.mpr
    intro e he
    have align : ((equation M N d i).coeff (e none)).coeff e.some = (R i).coeff e := by
      simpa only [R, AlgEquiv.apply_symm_apply] using
        MvPolynomial.optionEquivLeft_coeff_some_coeff_none FX (Fin 2) e (R i)
    have live : ((equation M N d i).coeff (e none)).coeff e.some ≠ 0 :=
      align ▸ MvPolynomial.mem_support_iff.mp he
    have cnz : (equation M N d i).coeff (e none) ≠ 0 := fun zero => live (by rw [zero]; simp)
    refine ⟨(le_natDegree_of_ne_zero cnz).trans (AffineMarkRows.row_degree ..), ?_⟩
    have c := MvPolynomial.mem_restrictWeightAtMost.mp
      (AffineMarkRows.row_cap _ _ _ _ _ _ hA hB hC _ _ _ (e none)) e.some (MvPolynomial.mem_support_iff.mpr live)
    rwa [← Finsupp.degree_eq_weight_one] at c
  have tests (z : ↥S) : WordSurfaceMarks.hits (P z) R = WordSurfaceMarks.hits (point F z.val) (rows M N d) := by
    ext i
    rw [WordSurfaceMarks.hit, WordSurfaceMarks.hit]
    change MvPolynomial.eval (fun j => Option.elim j _ _) (R i) = 0 ↔ _
    rw [MvPolynomial.optionEquivLeft_elim_eval, show MvPolynomial.optionEquivLeft FX (Fin 2) (R i) =
      equation M N d i from AlgEquiv.apply_symm_apply .., Polynomial.eval_map]
    change NonlinearMarkRows.evaluate (seedPoint (M.label z.val)) (K1_14.atX (F.scalar z.val))
      (equation M N d i) = 0 ↔ MvPolynomial.eval (point F z.val) (rows M N d i) = 0
    rw [← OdeSurfaceBridge.read]
    rfl
  obtain ⟨enough, shared⟩ := nodal_count_hypotheses F sub N gp affine d physical dp owners
  have enough' (z : ↥S) : a ≤ (WordSurfaceMarks.hits (P z) R).card := by
    rw [tests z]; exact enough z
  have shared' (x y : ↥S) (ne : x ≠ y) :
      ((WordSurfaceMarks.hits (P x) R) ∩ (WordSurfaceMarks.hits (P y) R)).card ≤ d := by
    rw [tests x, tests y]; exact shared x y ne
  have result := WordUnconstrainedPrice.affine P R 1 (d*width) a d gap bound
    enough' shared'
  rw [Fintype.card_coe] at result
  exact add_fee F N _ _ _ result (total_fee F N gp affine width hA small)

theorem price_floor {u deleted maxHeight a} {M:P1.ModelAt maxHeight u deleted} {Γ T:Finset K}
    (F:P1.FamilyAt a M Γ) (sub:T⊆Γ) {parents:Finset Surface} {G:Pade.Row SeedField}
    (N:Native G) (gp:G.primitive) (affine:G.graphDegree=1) (width:ℕ) (wp:0<width)
    (total:∀ j i,(N.poly.coeff j).coeff i∈MvPolynomial.restrictWeightAtMost (fun _=>1) width)
    (small:width<p) (d:ℕ) (physical:(131071:ℤ)+M.overhead≤d) (dp:d<p)
    (pos:0<d) (gap:d<a) (an:a≤262144) (owners:Owned F T parents N) :
    T.card≤p*width+(3*(d*width)^2*(262144-d)^3)/(a-d)^3 := by
  have bound:=price F sub N gp affine width total small d physical dp gap owners
  unfold side at bound
  have card : Fintype.card I=262144 := Fintype.card_fin (2^18)
  rw [card] at bound
  have c:=NativeAffineLedger.three_floor (n:=262144) (a:=a) (d:=d) (marks:=T.card) (fee:=p*width)
    (c:=3) (h₀:=d*width) (h₁:=d*width) gap an (by simpa only [pow_two,Nat.mul_assoc] using bound)
  have positive:1≤d*width:=Nat.mul_le_mul pos wp
  rw [max_eq_right positive] at c
  simpa only [pow_two,Nat.mul_assoc] using c
end
end Research6966.NativeAffineTariff

end Merged_R6966ProofNativeAffineTariff

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

theorem equation_from_sheared_solution [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (f0 : (F.coeff 0).natDegree≤5) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (a : Polynomial (Polynomial K))
    (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (factor : (changedOrdinate (shearRatio a) F).natDegree≤4)
    (sourceCap : (changedOrdinate (shearRatio a) (source q T u)).natDegree≤J)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m)
    (tests : ∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧ E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  have gs := (source_bounds (by omega : 0<w) u).2.1
  have oCap := native_resultant_cap (shearRatio a) F (source q T u) s J slope gs factor sourceCap
  obtain ⟨G',E,proper',gheight,cap,ce,roots⟩ := B6407RectangularRegular.equation_from_solution
    hw hs hb x y fc F heq height hirr slope inv quart ord regular u v proper oCap primary tests
  let Q : BiPoly (Polynomial K) := resultant F G' 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G' q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper',cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

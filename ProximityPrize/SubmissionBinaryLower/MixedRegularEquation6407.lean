import ProximityPrize.SubmissionBinaryLower.MixedRegularInterpolate6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6407HomogeneousShear
open B6402FibreSlice BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

theorem triEval_constant (Q : BiPoly K) (z : K) (P : K[X]) :
    triEval (Q.map (mapRingHom Polynomial.C)) z P=Q.eval P := by
  unfold triEval
  congr 1
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  simp [specializeZ,coeff_map]

/-- Proper scalar resultant for mixed regular interpolation over a single
ambient field. The two kinds of sites can use unrelated primary and miss
orders. No finite-field assumption is imposed on the ambient field. -/
theorem low_equation {w W WF s J : ℕ}
    (hw : 1<w) (hs : 1≤s) (a : K[X]) (an : a≠0) (ab : IsCoprime a a.derivative)
    (x : I↪K) (y : I→K) (m k b rho : I→ℕ) (kpos : ∀ i,1≤k i)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly K)
    (heq : constLift F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (lin : F.natDegree=1) (irr : Irreducible F) (inv : contactDeriv F=0) (wt : wdeg w F=WF)
    (factorCap : (changedOrdinate (loc a.derivative / loc a) F).natDegree=4)
    (ordF : ∀ i,twOrdGE (localized (x i) (C (y i)) fc) (k i))
    (exactOrd : ∀ i,∃ p q,p+q=k i ∧ twCoeff (localized (x i) (C (y i)) fc) p q≠0)
    (c : I→K)
    (shape : ∀ i,ordinateHom (x i) (C (y i)) ((constLift F).coeff 1)=monomial (rho i) (C (c i)))
    (cne : ∀ i,c i≠0)
    (budget : mixedBudget w W WF s J a.natDegree m k b) :
    ∃ Q : BiPoly K,Q≠0 ∧ Q.natDegree≤J+4*s ∧
      ∀ P : K[X],P.natDegree≤w → evalContact F P=0 →
        W<(∑ i,if P.eval (x i)=y i then 2*m i else 2*b i) → Q.eval P=0 := by
  obtain ⟨u,v,out,prim,tests⟩ := interpolate_mixed hw hs a an ab x (fun i => C (y i))
    (fun i => (natDegree_C (y i)).le) m k b fc F heq lin irr.ne_zero inv wt factorCap ordF exactOrd budget
  let G := shearedSource a w W s J u
  obtain ⟨_,gs,_,gcap⟩ := shearedSource_bounds an ab hw u
  have ndvd : ¬F∣G := by
    rintro ⟨H,e⟩
    apply out
    exact ⟨H,e.symm⟩
  let Q := resultant F G 1 s
  have qne : Q≠0 := padded_proper F G s irr lin gs ndvd
  have qcap : Q.natDegree≤J+4*s := native_resultant_cap _ F G s J lin gs factorCap.le
    ((changedOrdinate_cap _ _ _).mpr gcap)
  let ua := extendedNativeLM a w W s J u
  have lift : source 0 0 ua=constLift G := source_reconstructed an ab hw u
  have res : resultant (constLift F) (source 0 0 ua) 1 s=Q.map (mapRingHom Polynomial.C) := by
    rw [lift]
    exact resultant_map_map _ _ _ _ _
  have rcap : (resultant (constLift F) (source 0 0 ua) 1 s).natDegree≤J+4*s := by
    rw [res]
    exact natDegree_map_le.trans qcap
  have ld : (constLift F).natDegree=1 := (mapCPoly_slope _ C_injective F).trans lin
  have ii : contactDeriv (constLift F)=0 := by
    rw [←mapCPoly_contact,inv,map_zero]
  have ln : constLift F≠0 := fun e => irr.ne_zero (by rw [←constLift_spec F 0,e]; simp [evalZContact])
  refine ⟨Q,qne,qcap,?_⟩
  intro P pd onF load
  have e := mixed_capture hw hs x (fun i => C (y i)) m k b rho kpos fc (constLift F) heq ln ld ii
    ordF 0 (fun i => C (c i)) shape (fun i => by simpa using cne i)
    ua v rcap prim tests P pd (by rw [constLift_spec]; exact onF) (by simpa only [eval_C] using load)
  rw [res,triEval_constant] at e
  exact e

theorem cardinality_of_equation (Q : BiPoly K) (qne : Q≠0) (S : Finset (K[X]))
    (all : ∀ P∈S,Q.eval P=0) : S.card≤Q.natDegree := by
  have sub : S⊆Q.roots.toFinset := by
    intro P hp
    exact Multiset.mem_toFinset.mpr ((mem_roots qne).mpr (all P hp))
  exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

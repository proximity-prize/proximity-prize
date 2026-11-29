import ProximityPrize.SubmissionBinaryLower.GradedShearInterpolation6407
import ProximityPrize.SubmissionBinaryLower.LocatorOrder
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearedP64

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate P64LineOrder P64Caps.Weighted
open B6402LocatorDivision B6402LocatorOrder B6407GradedShear
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

theorem cleared_from_solution [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (hb : b≤m)
    (x : I↪K) (y : I→K[X])
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m)
    (tests : ∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
      ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤J+4*s ∧
      weightedSupportDegree Q w≤W+s*(WF-(w-1))-2*b*Fintype.card I ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      (∀ i,2*(m-b)+3*s≤lineOrd Q (x i) (y i)) ∧
      E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  have hw0 : 0<w := by omega
  let G := source q T u
  obtain ⟨Gd,Gr,Gw,Gz⟩ := source_bounds hw0 u
  have top_ne : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have orders (i : I) : OrdGE (resultant F G 1 s) (x i) (y i) (2*m+3*s) := by
    rw [heq]
    have o := B6401ResLineOrd.ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ top_ne) (ord i) (primary i)
    simpa only [G,source,show (2:ℕ)≠0 by decide,ite_false,show 2*2-1=3 by decide,Nat.mul_comm 3 s] using o
  have form (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (B6402RegularWitness.quartic F (x i)) := by
    have h := B6402OrderTwoFibres.form hw0 (x i) (y i) fc F heq (ord i) slope inv quart.le
    simpa only [B6402RegularWitness.top F (x i) (y i) quart.le] using h
  obtain ⟨E,hE,safe⟩ := B6402RegularExceptions.excluded F q H height x Finset.univ
    (fun i _ => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regular i) (form i))
  have loc (i : I) : C ((X : (Polynomial K)[X])-C (C (x i)))^(2*b)∣resultant F G 1 s := by
    apply B6402RegularLocator.regular_locator F G (x i) (y i) m b s J
      slope.le Gr inv Gd _ qcap (orders i) (tests i)
    intro h
    obtain ⟨a,e⟩ := h
    exact regular i (by simp [evalXAt,e])
  let p := resultant F G 1 s
  obtain ⟨Q,nq,fact⟩ := factored x Finset.univ b p proper (fun i _ => loc i)
  have nl := loc_ne x (Finset.univ : Finset I) b
  have ycap : Q.natDegree≤J+4*s := by
    change p.natDegree≤J+4*s at qcap
    rw [fact,natDegree_mul nl nq] at qcap
    omega
  have before : weightedSupportDegree p w≤W+s*(WF-(w-1)) := by
    simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
  have after : weightedSupportDegree Q w≤W+s*(WF-(w-1))-2*b*Fintype.card I := by
    rw [fact,weightedSupportDegree_mul _ _ _ nl nq,weighted_locator,Finset.card_univ] at before
    omega
  have wgt := B6402RegularSystem.resultant_weight F G q H T s height Gz
  have seedCap : ∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply quotient_seed p _ Q proper fact
    intro j a
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  have lower (i : I) : 2*(m-b)+3*s≤lineOrd Q (x i) (y i) := by
    have l := residual_line x (Finset.univ : Finset I) b i (y i) p Q nq fact
    simp only [Finset.mem_univ,ite_true] at l
    have o := (ordGE_iff proper _ _ _).mp (orders i)
    change 2*m+3*s≤lineOrd p (x i) (y i) at o
    omega
  refine ⟨Q,E,nq,ycap,after,seedCap,lower,by simpa only [Finset.card_univ] using hE,?_⟩
  intro z hz P fits pd agree root load
  have unclean : BCHKSSubstitutionVanish.triEval p z P=0 := by
    have primary' (i : I) := primary i
    have mm : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i)))
        (if i∈(Finset.univ : Finset I) then m else m-b) := by
      intro i
      simpa only [Finset.mem_univ,ite_true] using primary' i
    apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤w) x y z P pd fc (decode (width q T) u)
      (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl Gr Gw Finset.univ fits m b hb
      mm root (fun i hi => (agree i).mp hi) _ (by simpa only [Finset.card_univ] using load)).2
    intro i _ hm
    have miss : P.eval (x i)≠(y i).eval z := fun hit => hm ((agree i).mpr hit)
    exact B6402RegularWitness.regular_miss F G (x i) (y i) z P s b slope.le Gr root (form i)
      (safe z hz i (Finset.mem_univ _)) miss (loc i)
  rw [fact,P64Cofactor.triEval_mul] at unclean
  exact (mul_eq_zero.mp unclean).resolve_left (curve_ne x Finset.univ b z P)

end ProximityPrize.SubmissionBinaryLower.B6407ShearedP64

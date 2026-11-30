import ProximityPrize.SubmissionBinaryLower.MixedGradedCapture6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedFibre6407
import ProximityPrize.SubmissionBinaryLower.LocatorOrder
import ProximityPrize.SubmissionBinaryLower.MixedRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]


private theorem generic_power (n : ℕ) (h : n≤5) :
    Bounds ((X:Fibre K)^n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
  rw [←map_pow,coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

theorem interpolate_hybrid {w W WF s q T H J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB ∨ J+s≤JB)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (k m b : I→ℕ) (br regularPrimary : R→ℕ) (be er : E→ℕ)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (hy : ∀ i,(y i).natDegree≤q)
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (testOrder : ∀ r,2*regularPrimary r+3*s≤resultantOrder (m (reg r)) (k (reg r)) s)
    (regForm : ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))))
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (L : E→Fibre K) (db : E→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (er5 : ∀ i,er i≤5) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows E s JB T H be)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤J+4*s ∧
      excluded.card≤Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤T+s*H) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        W<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  obtain ⟨u,v,proper,capG,primary,rtests,etests⟩  := interpolate_with_regular_depths hw hs hH hJB x y hy k m reg ex br regularPrimary be
    fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X:Fibre K)^er i) L db hd hLne
    (fun i => generic_power (er i) (er5 i)) hL surplus
  have gs := (source_bounds ((by decide : 0<1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree≤J+4*s :=
    B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  obtain ⟨E,loss,seed,_,van⟩ := capture_from_ordered_solution hw hs x y reg ex k m b br regularPrimary be er mark
    fc F heq height irr slope inv quartic ord testOrder regForm regF u v proper bound primary rtests L exForm etests
  refine ⟨_,E,proper,bound,loss,seed,?_⟩
  intro z hz P fits pd root agree load
  have load' : W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) := by
    refine load.trans_le (Finset.sum_le_sum ?_)
    intro i _
    by_cases hit : i∈fits
    · simp only [ite_eq_left hit,ite_eq_left ((agree i).mp hit),le_refl]
    · simp only [ite_eq_right hit,ite_eq_right (fun e => hit ((agree i).mpr e)),le_refl]
  exact van z hz P pd root load'

end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

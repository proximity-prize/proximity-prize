import ProximityPrize.SubmissionBinaryLower.MixedP64Capture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402MixedDegree B6402RegularSystem
open B6402ExceptionalSystem B6402ExceptionalQuartic B6402InterpolationPrice B6402HardAuxiliary
open B6402RegularWitness B6402FibreSlice B6402RegularLocator P64LineOrder B6402JointMissSystem
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I] [DecidableEq I]

theorem mixed_total_equation {w W WF s q T H m b J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (hJB : W/(w-1)≤JB) (hJ2 : 2≤JB) (regRoom : 2*m≤J+s) (badRoom : 2*m≤JB+s)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (quarticDeg : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (charge : exceptionalCost s b*(T+1+(JB+16*b+2)*H)≤regularCost J s m b*(T+s*H+1))
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧ E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let k : I→ℕ := fun _ => 2
  let reg := regular k x F
  let bad := exceptional k x F
  let R := ↥reg
  let B := ↥bad
  let ff (i : I) := (localized (x i) (y i) fc).coeff 0
  let L (i : B) := tail (ff i.val)
  have mark : marked k=Finset.univ := by simp [marked,k]
  have split : Fintype.card R+Fintype.card B=Fintype.card I := by
    simp only [R,B,reg,bad,Fintype.card_coe,regular,exceptional,mark]
    simpa only [not_ne_iff,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not
        (s:=(Finset.univ : Finset I)) (p:=fun i => evalXAt (F.coeff 1) (x i)≠0)
  have exf (i : B) : evalXAt (F.coeff 1) (x i.val)=0 := (Finset.mem_filter.mp i.property).2
  have regf (i : I) (hi : i∈reg) : evalXAt (F.coeff 1) (x i)≠0 := (Finset.mem_filter.mp hi).2
  have bl (i : B) := B6402OrderTwoFibres.bad_site (by omega : 0<w) (x i.val) (y i.val) (hy i.val)
    fc F heq hirr slope height fdeg (ord i.val) (exf i)
  have total := slope_one_quartic F slope (fdeg 0) quarticDeg
  have fees := mixed_dims (R:=R) (B:=B) (Fintype.card I) s m b J JB T H split hH hJ2 regRoom badRoom hb charge
  have paid :
      Fintype.card I*Fintype.card (Seeds m s q T)+
        Fintype.card R*Fintype.card (Tests m s b J (T+s*H))+
        Fintype.card (BadRows B s m b JB T H)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))+
        Fintype.card (Columns B s JB T H b (fun _=>2)) := by
    unfold TotalSurplus at surplus
    rw [total] at surplus
    rw [Nat.mul_add] at surplus
    omega
  obtain ⟨u,v,proper,tcap,pr,regTests,badTests⟩ := mixed_total_interpolation
    hw hs hH hJB x y hy (fun i : R => i.val) (fun i : B => i.val) fc F heq height
    hirr slope inv hirrK (slope_one_quartic F slope (fdeg 0) quarticDeg) fdeg ord exactOrd
    (fun _ => (Polynomial.X : Fibre K)^3) L (fun _ => 2) (fun _ => hJ2)
    (fun i => (bl i).2.1) (fun _ => B6402ExceptionalQuartic.ordinate_cube)
    (fun i => (bl i).2.2) paid
  let G := source q T u
  let Q := resultant F G 1 s
  obtain ⟨ig,dg,wg,hg⟩ := source_bounds (by omega : 0<w) u
  have hf1 : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have oR (i : I) : OrdGE Q (x i) (y i) (2*m+3*s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    simpa only [show 2*2-1=3 from rfl,show (2:ℕ)≠0 by decide,ite_false,Nat.mul_comm s 3,G,source] using
      ordGE_resultant_deg1_ge (by omega) hs (x i) (y i) fc (decode (width q T) u)
        (decode (localWidth q (T-H)) (v i)) (heq ▸ hf1) (ord i) (pr i)
  have quart (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (quartic F (x i)) := by
    simpa only [top F (x i) (y i) quarticDeg.le] using
      B6402OrderTwoFibres.form (by omega : 0<w) (x i) (y i) fc F heq (ord i) slope inv quarticDeg.le
  obtain ⟨E,ex,heE⟩ := B6402RegularExceptions.excluded F q H height x reg
    (fun i hi => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regf i hi) (quart i))
  have degQ : Q.natDegree≤J+4*s := by
    apply B6402MissedFibres.resultant_ordinate_degree F G s J (fdeg 0) quarticDeg.le
    intro j _ ne
    exact totalCap_coeff (totalDegree_le.mp tcap) j ne
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have bd := B6402RegularSystem.resultant_weight F G q H T s height hg a j n ne
    simp only [zero_mul,zero_add,one_mul] at bd
    omega
  have loc (i : I) (hi : i∈reg) : C ((Polynomial.X : (Polynomial K)[X])-C (C (x i)))^(2*b) ∣ Q := by
    apply regular_locator F G (x i) (y i) m b s J slope.le dg inv ig
    · rintro ⟨a,ha⟩
      exact regf i hi (by simp [evalXAt,ha])
    · exact degQ
    · exact oR i
    · exact regTests ⟨i,hi⟩
  refine ⟨Q,E,proper,degQ,zcap,ex.trans (Nat.mul_le_mul_right H (Finset.card_le_univ _)),?_⟩
  intro z hz P fits hp hfit onF load
  apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤w) x y z P hp fc (decode (width q T) u)
    (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl dg wg (marked k) fits m b hb
    (fun i => by simpa only [mark,Finset.mem_univ,ite_true] using pr i)
    onF (fun i hi => (hfit i).mp hi) ?_ (by simpa [mark] using load)).2
  intro i hi hm
  have miss : P.eval (x i)≠(y i).eval z := fun eq => hm ((hfit i).mpr eq)
  by_cases hgood : evalXAt (F.coeff 1) (x i)≠0
  · have hR : i∈reg := Finset.mem_filter.mpr ⟨hi,hgood⟩
    exact regular_miss F G (x i) (y i) z P s b slope.le dg onF (quart i) (heE z hz i hR) miss (loc i hR)
  · let r : B := ⟨i,Finset.mem_filter.mpr ⟨hi,not_ne_iff.mp hgood⟩⟩
    exact B6402MissWitness.exceptional_miss (x i) (y i) z P fc (decode (width q T) u) 3 b (L r)
      (bl r).1 (badTests r) (heq ▸ onF) miss

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

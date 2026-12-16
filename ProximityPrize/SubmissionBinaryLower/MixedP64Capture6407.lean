import ProximityPrize.SubmissionBinaryLower.TotalDegreeInterpolation6407
import ProximityPrize.SubmissionBinaryLower.HardAuxiliary
import ProximityPrize.SubmissionBinaryLower.LocatorOrder
set_option Elab.async false

-- merged module TotalDegreeMixedMiss6407
section Merged_TotalDegreeMixedMiss6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

noncomputable abbrev BadRows (B : Type*) (s m b J T H : ℕ) :=
  Targets Empty B s m b J T H

theorem mixed_dims {R B : Type*} [Fintype R] [Fintype B]
    (n s m b J JB T H : ℕ)
    (part : Fintype.card R+Fintype.card B=n)
    (hH : H≤T) (hJB : 2≤JB) (b1 : 2*m≤J+s) (b2 : 2*m≤JB+s) (hb : b≤m)
    (charge : exceptionalCost s b*(T+1+(JB+16*b+2)*H)≤regularCost J s m b*(T+s*H+1)) :
    Fintype.card R*Fintype.card (B6402RegularSystem.Tests m s b J (T+s*H))+
      Fintype.card (BadRows B s m b JB T H)≤
      Fintype.card (Columns B s JB T H b (fun _=>2))+n*Fintype.card (B6402RegularSystem.Tests m s b J (T+s*H)) := by
  have e0 := extra_price Empty B s m b JB T H hJB hH b2 hb
  simp only [Fintype.card_empty,zero_mul,add_zero] at e0
  have e1 := Nat.mul_le_mul_left (Fintype.card B) charge
  have e2 := congrArg (· * (regularCost J s m b*(T+s*H+1))) part
  rw [Nat.add_mul] at e2
  rw [B6402RegularSystem.card_tests m s b J _ b1 hb]
  change Fintype.card R*(regularCost J s m b*(T+s*H+1))+
    Fintype.card (BadRows B s m b JB T H)≤
    Fintype.card (Columns B s JB T H b (fun _=>2))+n*(regularCost J s m b*(T+s*H+1))
  unfold BadRows
  omega

/-- Use the ordinary total-degree cap for the regular equations and a separate
spatially derived ordinate cap for the exceptional equations. -/
theorem mixed_total_interpolation {w W WF s q T H m b J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (reg : R→I) (bad : B→I)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F=5)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : Fintype.card I*Fintype.card (Seeds m s q T)+
        Fintype.card R*Fintype.card (B6402RegularSystem.Tests m s b J (T+s*H))+
        Fintype.card (BadRows B s m b JB T H)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))+
        Fintype.card (Columns B s JB T H b db)) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ r : R,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) b
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := TotalSlots w W s q T J→K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let C := Columns B s JB T H b db→K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let L₂ : ((U×V)×C)→ₗ[K]((Global K w W s q T×V)×C) :=
    (L₁.comp (LinearMap.fst K (U×V) C)).prod (LinearMap.snd K (U×V) C)
  let sourceRead := (extend w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K](R→B6402RegularSystem.Tests m s b J (T+s*H)→K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) m b J (T+s*H)).comp sourceRead)
  let BRows := joint (V:=V) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T)
    F Empty.elim Empty.elim bx byv bf a L m b JB H db
  let rows := primaryRows.prod (regularRows.prod (BRows.comp L₂))
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0<w := by omega
  have hfc := heq ▸ height
  have hf r j : Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
    shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
  have unique : ∀ u,rows u=0 → out u=0 → u=0 := by
    rintro ⟨⟨u,v⟩,z⟩ eq eu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (extend w W s q T J u,v)=0 :=
      congrArg Prod.fst eq
    change u=0 at eu
    have uu : extend w W s q T J u=0 := by rw [eu,map_zero]
    have vz : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw0 hs hH hy hfc ord exactOrd
      (extend w W s q T J u,v) p uu
    have ez : BRows ((extend w W s q T J u,v),z)=0 := congrArg (fun p => p.2.2) eq
    rw [uu,vz] at ez
    have zz : z=0 := no_extra_kernel F Empty.elim Empty.elim bx byv bf a L m b JB H db
      z ez hH hd hLne hf ha hL
    simp [eu,vz,zz]
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s q T ×
        ((R→B6402RegularSystem.Tests m s b J (T+s*H)→K)×(BadRows B s m b JB T H→K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
          (J-totalDegree F)→K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slope,total]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩ := exists_outside_multiples rows out (totalMultiples F w W s q T J) unique sz
  let U' := extend w W s q T J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (U',v)=0 := congrArg Prod.fst zero
  have proper := proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
  refine ⟨U',v,slope ▸ proper,total_source hw0 u,?_,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw0 hs hH hy hfc (U',v) hp
  · have er : regularRows ((u,v),z)=0 := congrArg (fun p => p.2.1) zero
    intro i l hl j lo hi
    have eo : B6402RegularSystem.equations F (x (reg i)) (y (reg i)) m b J (T+s*H) U'=0 :=
      congrFun er i
    exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) m b J H hw0
      (hy (reg i)) height U' eo l j hl lo hi
  · have eb : BRows ((U',v),z)=0 := congrArg (fun p => p.2.2) zero
    intro r
    let zr : ACols K s JB T H (db r) b := fun j t => z ⟨r,j,t⟩
    have hgr j : Bounds ((localSource (bx r) (byv r) U').coeff j) (s+3*j) JB T :=
      (shifted_source hw (bx r) (byv r) (hy (bad r)) U' j).mono le_rfl hJB le_rfl
    exact detects (bf r) (a r) (L r) (localSource (bx r) (byv r)) (U',zr)
      hH (hd r) (hf r) (ha r) (hL r) hgr
      (all_exceptional F Empty.elim Empty.elim bx byv bf a L m b JB H db ((U',v),z) eb r)

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_TotalDegreeMixedMiss6407

-- merged module MixedP64Capture6407
section Merged_MixedP64Capture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedP64

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402MixedDegree B6402RegularSystem
open B6402ExceptionalSystem B6402ExceptionalQuartic B6402InterpolationPrice B6402HardAuxiliary
open B6402RegularWitness B6402FibreSlice B6402RegularLocator P64LineOrder B6402JointMissSystem
open B6407TotalDegree P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I] [DecidableEq I]

theorem mixed_total_cleared {w W WF s q T H m b J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (hJB : W/(w-1)≤JB) (hJ2 : 2≤JB) (regRoom : 2*m≤J+s) (badRoom : 2*m≤JB+s)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (quarticDeg : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (charge : exceptionalCost s b*(T+1+(JB+16*b+2)*H)≤regularCost J s m b*(T+s*H+1))
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q w+2*b*(regular (fun _ => 2) x F).card≤W+s*(WF-(w-1)) ∧
      (∀ i,2*(m-b)+3*s≤lineOrd Q (x i) (y i)) ∧ E.card≤Fintype.card I*H ∧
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
  obtain ⟨R',rn,eq⟩ := factored x reg b Q proper loc
  have ln := loc_ne x reg b
  have ycap : R'.natDegree≤J+4*s := by
    rw [eq,natDegree_mul ln rn] at degQ
    omega
  have wp : weightedSupportDegree R' w+2*b*reg.card≤W+s*(WF-(w-1)) := by
    have before : weightedSupportDegree Q w≤W+s*(WF-(w-1)) := by
      simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF W 1 s fweight wg (by simpa using hwf)
    rw [eq,weightedSupportDegree_mul _ _ _ ln rn,weighted_locator,add_comm] at before
    exact before
  have order (i : I) : 2*(m-b)+3*s≤lineOrd R' (x i) (y i) := by
    have o := (ordGE_iff proper _ _ _).mp (oR i)
    change 2*m+3*s≤lineOrd Q (x i) (y i) at o
    have h := residual_line x reg b i (y i) Q R' rn eq
    split_ifs at h <;> omega
  refine ⟨R',E,rn,ycap,quotient_seed Q _ R' proper eq _ zcap,wp,order,
    ex.trans (Nat.mul_le_mul_right H (Finset.card_le_univ _)),?_⟩
  intro z hz P fits hp hfit onF load
  have original : BCHKSSubstitutionVanish.triEval Q z P=0 := by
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
  rw [eq,P64Cofactor.triEval_mul] at original
  exact (mul_eq_zero.mp original).resolve_left (curve_ne x reg b z P)

end ProximityPrize.SubmissionBinaryLower.B6407MixedP64

end Merged_MixedP64Capture6407

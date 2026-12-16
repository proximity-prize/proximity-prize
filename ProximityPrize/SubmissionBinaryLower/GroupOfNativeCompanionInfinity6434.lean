import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearCapture6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407

-- Source unit GradedShearInterpolation6407.lean
section UnitOfGradedShearInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice B6407ScaledShearPullback
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

noncomputable def nativeRead (w W s q T : ℕ) : (CP K)→ₗ[K]Global K w W s q T where
  toFun := B6402QuotientSpace.read w W s q T
  map_add' _ _ := by funext i; simp [B6402QuotientSpace.read,coord]
  map_smul' _ _ := by funext i; simp [B6402QuotientSpace.read,coord,Polynomial.coeff_smul]

noncomputable def gradedNative (a : R K) (w W s q T J : ℕ) :
    (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) →ₗ[K] Global K w W s q T :=
  (nativeRead w W s q T).comp (gradedSource a w W s q T J)

attribute [local irreducible] gradedSource

theorem reconstructed_native {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1< w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :
    source q T (gradedNative a w W s q T J u)=gradedSource a w W s q T J u := by
  obtain ⟨gi,gs,gw,gm,_⟩ := gradedSource_bounds an ab w W s q T J hw u
  obtain ⟨v,e⟩ := source_spans (by omega : 0< w) _ gi gs gw gm
  change source q T (B6402QuotientSpace.read w W s q T
    (gradedSource a w W s q T J u))=_
  rw [←e,read_source (by omega)]

attribute [local irreducible] gradedNative



end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfGradedShearInterpolation6407

-- Source unit GradedShearOrdinateSupport6407.lean
section UnitOfGradedShearOrdinateSupport6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402MixedDegree B6402ExceptionalSupport B6402ExceptionalInterpolation B6407HomogeneousShear
open B6402ExceptionalSystem
open scoped BigOperators
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

theorem graded_ordinate_zero (a : K[X][X]) (w W s q T J : ℕ) (hw : 0< w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
    (k j : ℕ) (hj : J+s< j) : ((gradedSource a w W s q T J u).coeff k).coeff j=0 := by
  change ((∑ d : Grades w W s q T J a.natDegree (seedDegree a),
    nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d).coeff k).coeff j=0
  simp only [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d _
  apply grade_term a w W s q T J hw u d k j
  have h := d.property.2.1
  unfold cut at h
  omega

theorem shifted_graded_native {a : K[X][X]} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    {w W s q T J : ℕ} (hw : 1< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) (j : ℕ) :
    Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+3*j) (J+s) T := by
  let v := gradedNative a w W s q T J u
  have hw0 : 0< w := by omega
  have h := B6402LocalSupport.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
  have wt (e : KerDIdx w W s) (hn : decode (width q T) v e≠0) :
      (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T := by
    have hg := decode_with_grade (fun e : KerDIdx w W s => q*B6402SeedCoordinates.grade e.1) T v e hn
    change (decode (width q T) v e).natDegree+q*B6402SeedCoordinates.grade e.1≤ T at hg
    have le := Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
    unfold B6402SeedCoordinates.grade at hg
    omega
  have wy (e : KerDIdx w W s) (hn : decode (width q T) v e≠0) :
      2*e.1.2.2.1+e.1.2.1≤ J+s := by
    have identity : coord (gradedSource a w W s q T J u) e=decode (width q T) v e := by
      rw [←reconstructed_native an ab w W s q T J hw u]
      change coord (∑ e',cC (decode (width q T) v e')*kerDBasisPoly e'.1) e=_
      exact coord_sum hw0 _ _
    by_contra! he
    apply hn
    rw [←identity]
    unfold coord
    rw [graded_ordinate_zero a w W s q T J hw0 u _ _ he,coeff_zero]
  exact (h wt wy j).mono (by omega) le_rfl le_rfl

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfGradedShearOrdinateSupport6407

-- Source unit MixedP64Capture6407.lean
section UnitOfMixedP64Capture6407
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


end ProximityPrize.SubmissionBinaryLower.B6407MixedP64

end Merged_MixedP64Capture6407
end UnitOfMixedP64Capture6407

-- Source unit MixedTotalInterpolation6407.lean
section UnitOfMixedTotalInterpolation6407
set_option Elab.async false

-- merged module MixedGradedShear6407
section Merged_MixedGradedShear6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

/-- Separate dependent fibres allow different missed-coordinate depths at
order-one and exceptional order-two sites in the same interpolation. -/
abbrev ExceptionalColumns (B : Type*) (s JB T H : ℕ) (depth degree : B→ℕ) :=
  Σ i : B,Σ j : Fin (depth i),↥(auxBox s JB T H (degree i) j.val)

abbrev ExceptionalRows (B : Type*) (s JB T H : ℕ) (depth : B→ℕ) :=
  Σ i : B,Σ j : Fin (depth i),↥(testBox s JB T H j.val)

/-- Native shear slots with arbitrary primary contact orders and independently
selected regular and exceptional missed-coordinate rows. -/
theorem interpolate_with_regular_depths {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB ∨ J+s≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth regularPrimary : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→ K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (gradedNative d w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := primaryRows.prod (regularRows.prod BRows)
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0< w := by omega
  have hfc := heq ▸ height
  have hf r j : Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
    shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
  have unique : ∀ u,rows u=0 → out u=0 → u=0 := by
    rintro ⟨⟨u,v⟩,z⟩ eq eu
    have p : primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
      congrArg Prod.fst eq
    change u=0 at eu
    have uu : gradedNative d w W s q T J u=0 := by rw [eu,map_zero]
    have vz : v=0 := zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
      (gradedNative d w W s q T J u,v) p uu
    have ez : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) eq
    have zz : z=0 := by
      funext ⟨i,j,t⟩
      let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
      have e : sourceRead ((u,v),z)=0 := uu
      have et := bz ((u,v),z) ez i
      change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
        (sourceRead ((u,v),z),zread i z)=0 at et
      rw [e] at et
      have hG (j : ℕ) : Bounds ((g 0).coeff j) (s+3*j) JB T := by
        simp only [map_zero,coeff_zero]
        exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
      have h := B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
        hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
      exact congrFun (congrFun h j) t
    simp [eu,vz,zz]
  have sz :
      Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
        Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-4) d.natDegree (seedDegree d)→ K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨co,inj⟩ := gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
  obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩ := exists_outside_bad rows out _ co inj unique sz
  let U' := gradedNative d w W s q T J u
  have hp : primary primaryOrder orders x y fc (U',v)=0 := congrArg Prod.fst zero
  have proper := graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
  have cap' := (gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
  have r := reconstructed_native dn dp w W s q T J hw u
  refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
  · exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
  · have er : regularRows ((u,v),z)=0 := congrArg (fun p => p.2.1) zero
    intro i l hl j lo hi
    have eo : B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
      congrFun er i
    exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
      (hy (reg i)) height U' eo l j hl lo hi
  · have eb : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) zero
    intro i
    have e := bz ((u,v),z) eb i
    let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
    change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
    have gr j : Bounds ((g U').coeff j) (s+3*j) JB T := by
      rcases hJB with h | h
      · exact (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
      · exact (shifted_graded_native dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
    exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
      hH (hd i) (hf i) (ha i) (hL i) gr e

theorem interpolate_with_support {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB ∨ J+s≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) :=
  interpolate_with_regular_depths hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
    (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
    cap fdeg ord exactOrd a L db hd hLne ha hL surplus

theorem interpolate {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) :=
  interpolate_with_support hw hs hH (Or.inl hJB) x y hy orders primaryOrder reg bad regularDepth exceptionalDepth
    fc F heq height hirr slope inv hirrK d dn dp cap fdeg ord exactOrd a L db hd hLne ha hL surplus

end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

end Merged_MixedGradedShear6407

-- merged module MixedTotalInterpolation6407
section Merged_MixedTotalInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

/-- Total-degree columns with variable primary contact and missed-site depths. -/
theorem interpolate {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (total : totalDegree F=5)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := TotalSlots w W s q T J→ K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→ K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (B6407TotalDegree.extend w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := primaryRows.prod (regularRows.prod BRows)
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0< w := by omega
  have hfc := heq ▸ height
  have hf r j : Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
    shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
  have unique : ∀ u,rows u=0 → out u=0 → u=0 := by
    rintro ⟨⟨u,v⟩,z⟩ eq eu
    have p : primary primaryOrder orders x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
      congrArg Prod.fst eq
    change u=0 at eu
    have uu : B6407TotalDegree.extend w W s q T J u=0 := by rw [eu,map_zero]
    have vz : v=0 := zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
      (B6407TotalDegree.extend w W s q T J u,v) p uu
    have ez : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) eq
    have zz : z=0 := by
      funext ⟨i,j,t⟩
      let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
      have e : sourceRead ((u,v),z)=0 := uu
      have et := bz ((u,v),z) ez i
      change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
        (sourceRead ((u,v),z),zread i z)=0 at et
      rw [e] at et
      have hG (j : ℕ) : Bounds ((g 0).coeff j) (s+3*j) JB T := by
        simp only [map_zero,coeff_zero]
        exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
      have h := B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
        hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
      exact congrFun (congrFun h j) t
    simp [eu,vz,zz]
  have sz :
      Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-5)→ K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  have sz' : Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
          (J-totalDegree F)→ K) < Module.finrank K ((U×V)×C) := by
    rw [slope,total]
    exact sz
  obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩ := exists_outside_multiples rows out
    (totalMultiples F w W s q T J) unique sz'
  let U' := B6407TotalDegree.extend w W s q T J u
  have hp : primary primaryOrder orders x y fc (U',v)=0 := congrArg Prod.fst zero
  have proper := proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
  refine ⟨U',v,slope ▸ proper,total_source hw0 u,?_,?_,?_⟩
  · exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
  · have er : regularRows ((u,v),z)=0 := congrArg (fun p => p.2.1) zero
    intro i l hl j lo hi
    have eo : B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
      congrFun er i
    exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
      (hy (reg i)) height U' eo l j hl lo hi
  · have eb : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) zero
    intro i
    have e := bz ((u,v),z) eb i
    let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
    change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
    have gr j : Bounds ((g U').coeff j) (s+3*j) JB T :=
      (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
    exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
      hH (hd i) (hf i) (ha i) (hL i) gr e

/-- Total degree controls the ordinate cap needed by mixed native capture. -/
theorem resultant_ordinate_cap (F G : ContactPoly (Polynomial K)) (s J : ℕ)
    (f0 : (F.coeff 0).natDegree≤5) (f1 : (F.coeff 1).natDegree≤4)
    (cap : totalDegree G≤ J) : (resultant F G 1 s).natDegree≤ J+4*s := by
  apply B6402MissedFibres.resultant_ordinate_degree F G s J f0 f1
  intro j _ ne
  exact totalCap_coeff (totalDegree_le.mp cap) j ne

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

end Merged_MixedTotalInterpolation6407
end UnitOfMixedTotalInterpolation6407

-- Source unit MixedGradedFibre6407.lean
section UnitOfMixedGradedFibre6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found P64LineOrder
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The native local zero-slope fibre, with its ordinary root removed.
For orders one and two, the remaining ordinate degrees are at most four
and two respectively. -/
theorem exceptional_fibre {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (i : I) (bad : B6407LabelFibre.exceptional f i) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 (5-(2*f.k i-1)) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^(2*f.k i-1)*L := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  let p := (localized x y f.fc).coeff 0
  have h0 : ordinateHom x y (f.F.coeff 1)=0 := by
    change taylor y (evalXAt (f.F.coeff 1) x)=0
    rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
  have ep : p=g.map C := by
    unfold p g
    rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
  obtain ⟨L,deg,lc,form⟩ := B6407LabelFibre.tail_data f i bad
  have hn : L≠0 := leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
  have hs (b : ℕ) : (L.coeff b).natDegree≤ H :=
    B6407LabelFibre.tail_seed_cap f i height bad L form b
  refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
  · have support (a b j : ℕ) (nz : c3 (L.map C : Fibre K) a b j≠0) :
        a=0 ∧ b≤5-(2*f.k i-1) ∧ j≤ H := by
      have az : a=0 := by
        by_contra n
        apply nz
        simp [c3,coeff_map,coeff_C,n]
      have e : (L.coeff b).coeff j≠0 := by
        simpa only [c3,coeff_map,coeff_C_zero,az] using nz
      have Cn : L.coeff b≠0 := fun z => e (by rw [z,coeff_zero])
      exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
    refine ⟨?_,?_,?_⟩
    · intro a b j nz
      simp [(support a b j nz).1]
    · intro a b j nz
      simpa using (support a b j nz).2.1
    · intro a b j nz
      simpa using (support a b j nz).2.2
  · change p=_
    rw [ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]


end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfMixedGradedFibre6407

-- Source unit DegreeOne40.lean
section UnitOfDegreeOne40
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
open B6407OffPlaneTangent B6407Prefix B6407NativeLabelAssembly
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X


open B6407Table4Common B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found
open B6407HybridP64 (linePow)

def CubicJetsStable {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  ∀ i : I, (seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0).eval z=0 →
    seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0=0

private theorem drop40 {J : Type} [Fintype J] (p : J→ K[X]) (H : ℕ)
    (cap : ∀ j,(p j).natDegree≤ H) :
    ∃ E : Finset K,E.card≤ Fintype.card J*H ∧ ∀ z∉E,∀ j,(p j).eval z=0 → p j=0 := by
  classical
  let E := (Finset.univ : Finset J).biUnion fun ij => (p ij).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc
      E.card≤∑ ij : J,(p ij).roots.toFinset.card := Finset.card_biUnion_le
      _≤∑ _ij : J,H := Finset.sum_le_sum
        (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
      _=_ := by simp
  · intro z hz j root
    by_contra n
    apply hz
    apply Finset.mem_biUnion.mpr
    exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩


theorem stable_cubic_jets {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤1400000000*q ∧ ∀ z∉E,CubicJetsStable f z := by
  let p (i : I) := seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0
  have degree (i : I) : (p i).natDegree≤106*q :=
    seedJet_degree f.F _ _ q _ _ _ _ height ((B6407HybridP64.linePow_natDegree_le u₀ u₁ q) _)
  obtain ⟨E,loss,prop⟩ := drop40 p (106*q) degree
  refine ⟨E,loss.trans ?_,prop⟩
  rw [BinaryLargeGap.index_card,B6401Params.N]
  omega



noncomputable def nativeDegreeOne (D : KerD45Data) : ℕ :=
  (Finset.univ.filter fun i : I => D.k i=2 ∧
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ∧
    (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card

private theorem fibre_coeff (p : BiPoly K) (x y : K) (j : ℕ) :
    (((shiftBi x y p).coeff j).coeff 0)=(taylor y (p.map (evalRingHom x))).coeff j := by
  have hom : (evalRingHom (0:K)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro p
    simp [eval_comp]
  have eq : (shiftBi x y p).map (evalRingHom 0)=taylor y (p.map (evalRingHom x)) := by
    unfold shiftBi
    rw [Polynomial.map_comp,map_map,hom]
    simp [taylor_apply,add_comm]
  have h := congrArg (fun g : K[X] => g.coeff j) eq
  simpa only [coeff_map,Polynomial.coe_evalRingHom,coeff_zero_eq_eval_zero] using h

private theorem taylor_coeff_sum {R : Type*} [CommRing R] (p : R[X]) (x : R) (n k : ℕ)
    (d : p.natDegree< n) :
    (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)) := by
  nth_rw 1 [p.as_sum_range' n d]
  simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]






end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
end UnitOfDegreeOne40

-- Source unit NativeCompanionCross6438.lean
section UnitOfNativeCompanionCross6438
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz38 (v : K[X]) (vn : v≠0) : planeMap v≠0 :=
  fun z => vn ((IsFractionRing.injective K[X] E) (by simpa using z))

/-- If the second numerator is too tall for the first source, its product with
the first denominator is the unique leading term of the cross polynomial. -/
theorem cross_degree_split6438 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (Pn : A.P≠0) :
    let a : ℤ := (D.gj 2).natDegree
    let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
    let d₁ := spatialDegree A.layer.next
    let dy : ℤ := A.layer.den.natDegree
    let dz : ℤ := max B.num.natDegree B.den.natDegree
    let d₂ := spatialDegree B.next
    let dp := spatialDegree A.P
    let fo := spatialDegree (rationalOdd A.layer.next)
    4*(dz+dy) ≤ a+h-2*d₁+2*(fo-d₂) ∨ 2*d₂+4*(dz+dy) ≤ 2*dp := by
  have Mn : Ndom ≠ 0 := by
    intro z
    have d := locator_degree
    rw [z,natDegree_zero] at d
    omega
  have Yne : planeMap A.Y ≠ 0 :=
    nz38 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
  have fac : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y := A.layer.factor
  have degree := congrArg spatialDegree fac
  unfold nativeBetaCoefficient at degree
  rw [spatialDegree_div (nz38 _ (mul_ne_zero D.g2_ne_zero bn)) (nz38 _ Mn),
      spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) Yne,spatialDegree_pow A.layer.next_ne,
      spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
      natDegree_mul D.g2_ne_zero bn,locator_degree] at degree
  have ybound38 : 4*max A.layer.num.natDegree A.layer.den.natDegree≤ A.Y.natDegree :=
    alphaY_degree_lower (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
  have od := congrArg spatialDegree B.odd_eq
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ (nz38 _ B.den_ne)),
      spatialDegree_pow (nz38 _ B.den_ne),spatialDegree_algebraMap] at od
  dsimp only
  by_cases small : max B.num.natDegree B.den.natDegree + A.layer.den.natDegree ≤
      max A.layer.num.natDegree A.layer.den.natDegree + B.den.natDegree
  · left
    omega
  right
  have taller : B.den.natDegree < B.num.natDegree := by omega
  have Bn : B.num ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at taller
    omega
  have hi := natDegree_mul Bn A.layer.den_ne
  have lt : (A.layer.num*B.den).natDegree < (B.num*A.layer.den).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_le)
    omega
  have cross := A.cross_eq B
  have cn : planeMap (A.cross B) ≠ 0 := by
    intro z
    apply Pn
    rw [cross,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have pc := congrArg spatialDegree cross
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ cn),spatialDegree_pow cn,
      spatialDegree_algebraMap] at pc
  unfold NativeAlphaData.cross at pc
  rw [natDegree_add_eq_right_of_natDegree_lt lt,hi] at pc
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end UnitOfNativeCompanionCross6438

-- Source unit NativeCompanionInfinity6434.lean
section UnitOfNativeCompanionInfinity6434
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem high_degree (A : NativeAlphaData s p q R T) : 524288 ≤ A.nu.natDegree := by
  let L := ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right : ((C A.gamma)^4*L).natDegree ≤ 2 := by
    have t : L.natDegree ≤ 2 := by
      have a := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
      have b := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
      simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
      exact a.trans (max_le (by decide) b)
    have d := natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
    rw [natDegree_pow,natDegree_C,mul_zero,zero_add] at d
    exact d.trans t
  have form : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
  have d := natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
  rw [←form,locator_degree,natDegree_pow] at d
  omega

theorem companion_T_degree39 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (large : bound4 D s-2097152 < 4*spatialDegree R) :
    spatialDegree T+524288 ≤ spatialDegree R ∧ 4*spatialDegree R ≤ bound4 D s := by
  have pair := A.quartic_infinity Tn normal
  have ts : spatialDegree T+524288 ≤ spatialDegree R := by
    have h := high_degree A
    have nu : A.nu ≠ 0 := fun z => by rw [z,natDegree_zero] at h; omega
    have nn : planeMap A.nu ≠ 0 :=
      fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
    by_contra bad
    have hi : spatialDegree R < spatialDegree (planeMap A.nu*T) := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
    have low := pair.2.resolve_left un
    omega
  have exactHigh : A.nu.natDegree=524288 := by
    have hb := high_degree A
    let L := ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have right : ((C A.gamma)^4*L).natDegree ≤ 2 := by
      have t : L.natDegree ≤ 2 := by
        have a := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
        have b := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
        simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
        exact a.trans (max_le (by decide) b)
      have d := natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
      rw [natDegree_pow,natDegree_C,mul_zero,zero_add] at d
      exact d.trans t
    have form : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
    have hi : ((C A.gamma)^4*L).natDegree < (A.nu^4).natDegree := by rw [natDegree_pow]; omega
    have d := natDegree_add_eq_left_of_natDegree_lt hi
    rw [←form,locator_degree,natDegree_pow] at d
    omega
  have nn : planeMap A.nu ≠ 0 := by
    intro z
    have nu : A.nu=0 := (IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
    rw [nu,natDegree_zero] at exactHigh
    omega
  have lo : spatialDegree R ≤ spatialDegree T+524288 := by
    by_contra! h
    have hi : spatialDegree (planeMap A.nu*T) < spatialDegree R := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap,exactHigh]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt (mul_ne_zero nn Tn) Rn hi
    rw [add_comm] at un eq
    have low := pair.2.resolve_left un
    omega
  have tb := pair.1
  omega

/-- Treat the denominator and numerator contributions separately in the second
companion. The latter is controlled by the signed degree of R. -/
theorem split_infinity_6434 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (large : bound4 D s-2097152 < 4*spatialDegree R) :
    2097152-bound4 D s-4*(B.den.natDegree:ℤ) ≤ -4*spatialDegree (A.secondPhi B) ∨
    524288-spatialDegree R-(max B.num.natDegree B.den.natDegree:ℤ) ≤ -spatialDegree (A.secondPhi B) := by
  let u := R+planeMap A.nu*T
  let d := planeMap B.den
  let n := planeMap B.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  have pair := A.quartic_infinity Tn normal
  have ts : spatialDegree T+524288 ≤ spatialDegree R := by
    have h := high_degree A
    have nu : A.nu ≠ 0 := fun z => by rw [z,natDegree_zero] at h; omega
    have nn : planeMap A.nu ≠ 0 :=
      fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
    by_contra bad
    have hi : spatialDegree R < spatialDegree (planeMap A.nu*T) := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
    have low := pair.2.resolve_left un
    omega
  have eq : A.secondPhi B=d*u+g*n*T := by
    unfold secondPhi secondG alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u)≤ bound4 D s-2097152+4*(B.den.natDegree:ℤ) := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    change 4*spatialDegree u≤ bound4 D s-2097152 at b
    omega
  have second (hn : g*n*T≠0) : spatialDegree (g*n*T)≤ spatialDegree R+dz-524288 := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T≤_
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (B.num.natDegree:ℤ)≤ dz := le_max_left _ _
    omega
  rw [eq] at phi ⊢
  by_cases l : d*u=0
  · rw [l,zero_add] at phi ⊢
    have hb := second phi
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega
  by_cases r : g*n*T=0
  · rw [r,add_zero] at phi ⊢
    have hb := first phi
    omega
  rcases le_max_iff.mp (spatialDegree_add_le phi) with z|z
  · have hb := first l
    omega
  · have hb := second r
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end UnitOfNativeCompanionInfinity6434

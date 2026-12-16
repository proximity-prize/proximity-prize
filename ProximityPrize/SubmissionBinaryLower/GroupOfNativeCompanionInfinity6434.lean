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

def GradedSurplus (I : Type*) [Fintype I] (a : R K) (F : CP K) (w W s q T H m b J : ℕ) : Prop :=
  Fintype.card I*(Fintype.card (Seeds m s q T)+Fintype.card (Tests m s b J (T+s*H)))+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)) <
    Fintype.card (GradedSlots w W s q T J a.natDegree (seedDegree a))+
      Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))

theorem interpolate_graded {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : CP K)
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a : R K) (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio a) F).natDegree=4)
    (surplus : GradedSurplus I a F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧
      (changedOrdinate (shearRatio a) (source q T u)).natDegree≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := GradedSlots w W s q T J a.natDegree (seedDegree a)→ K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let L : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((gradedNative a w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→ Tests m s b J (T+s*H)→ K) :=
    LinearMap.pi (fun i => (equations F (x i) (y i) m b J (T+s*H)).comp
      ((gradedNative a w W s q T J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hw0 : 0< w := by omega
  have hfc := heq ▸ height
  have unique : ∀ uv,rows uv=0 → out uv=0 → uv=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (gradedNative a w W s q T J u,v)=0 :=
      congrArg Prod.fst hz
    change u=0 at hu
    have zu : gradedNative a w W s q T J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw0 hs hH hy hfc ord exactOrd
      (gradedNative a w W s q T J u,v) p zu
    simp [hu,zv]
  obtain ⟨co,inj⟩ := gradedBad_inj an ab w W s q T J hw F hirr.ne_zero slope inv cap
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s q T × (I→ Tests m s b J (T+s*H)→ K))+
        Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→ K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold GradedSurplus at surplus
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_bad rows out _ co inj unique sz
  let a' := gradedNative a w W s q T J u
  have proper := graded_proper an ab w W s q T J hw F hirr hirrK slope inv u hout
  have cap' := (gradedSource_bounds an ab w W s q T J hw u).2.2.2.2
  let be := reconstructed_native an ab w W s q T J hw u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (a',v)=0 := congrArg Prod.fst hz
  refine ⟨a',v,be.symm ▸ proper,be.symm ▸ cap',?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw0 hs hH hy hfc (a',v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations F (x i) (y i) m b J (T+s*H) a'=0 := congrFun he i
    exact tests_zero F (x i) (y i) m b J H hw0 (hy i) height a' hu l j hl lo hi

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

theorem mixed_dims {R B : Type*} [Fintype R] [Fintype B]
    (n s m b J JB T H : ℕ)
    (part : Fintype.card R+Fintype.card B=n)
    (hH : H≤ T) (hJB : 2≤ JB) (b1 : 2*m≤ J+s) (b2 : 2*m≤ JB+s) (hb : b≤ m)
    (charge : exceptionalCost s b*(T+1+(JB+16*b+2)*H)≤ regularCost J s m b*(T+s*H+1)) :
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
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (reg : R→ I) (bad : B→ I)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F=5)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : Fintype.card I*Fintype.card (Seeds m s q T)+
        Fintype.card R*Fintype.card (B6402RegularSystem.Tests m s b J (T+s*H))+
        Fintype.card (BadRows B s m b JB T H)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))+
        Fintype.card (Columns B s JB T H b db)) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ r : R,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) b
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := TotalSlots w W s q T J→ K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let C := Columns B s JB T H b db→ K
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
  let regularRows : ((U×V)×C)→ₗ[K](R→ B6402RegularSystem.Tests m s b J (T+s*H)→ K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) m b J (T+s*H)).comp sourceRead)
  let BRows := joint (V:=V) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T)
    F Empty.elim Empty.elim bx byv bf a L m b JB H db
  let rows := primaryRows.prod (regularRows.prod (BRows.comp L₂))
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0< w := by omega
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
        ((R→ B6402RegularSystem.Tests m s b J (T+s*H)→ K)×(BadRows B s m b JB T H→ K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
          (J-totalDegree F)→ K) < Module.finrank K ((U×V)×C) := by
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
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hb : b≤ m)
    (hJB : W/(w-1)≤ JB) (hJ2 : 2≤ JB) (regRoom : 2*m≤ J+s) (badRoom : 2*m≤ JB+s)
    (x : I↪K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (fweight : wdeg w F≤ WF) (hwf : w-1≤ WF)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (quarticDeg : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (charge : exceptionalCost s b*(T+1+(JB+16*b+2)*H)≤ regularCost J s m b*(T+s*H+1))
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤ J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q w+2*b*(regular (fun _ => 2) x F).card≤ W+s*(WF-(w-1)) ∧
      (∀ i,2*(m-b)+3*s≤ lineOrd Q (x i) (y i)) ∧ E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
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
  have bl (i : B) := B6402OrderTwoFibres.bad_site (by omega : 0< w) (x i.val) (y i.val) (hy i.val)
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
  obtain ⟨ig,dg,wg,hg⟩ := source_bounds (by omega : 0< w) u
  have hf1 : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have oR (i : I) : OrdGE Q (x i) (y i) (2*m+3*s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    simpa only [show 2*2-1=3 from rfl,show (2:ℕ)≠0 by decide,ite_false,Nat.mul_comm s 3,G,source] using
      ordGE_resultant_deg1_ge (by omega) hs (x i) (y i) fc (decode (width q T) u)
        (decode (localWidth q (T-H)) (v i)) (heq ▸ hf1) (ord i) (pr i)
  have quart (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (quartic F (x i)) := by
    simpa only [top F (x i) (y i) quarticDeg.le] using
      B6402OrderTwoFibres.form (by omega : 0< w) (x i) (y i) fc F heq (ord i) slope inv quarticDeg.le
  obtain ⟨E,ex,heE⟩ := B6402RegularExceptions.excluded F q H height x reg
    (fun i hi => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regf i hi) (quart i))
  have degQ : Q.natDegree≤ J+4*s := by
    apply B6402MissedFibres.resultant_ordinate_degree F G s J (fdeg 0) quarticDeg.le
    intro j _ ne
    exact totalCap_coeff (totalDegree_le.mp tcap) j ne
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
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
  have ycap : R'.natDegree≤ J+4*s := by
    rw [eq,natDegree_mul ln rn] at degQ
    omega
  have wp : weightedSupportDegree R' w+2*b*reg.card≤ W+s*(WF-(w-1)) := by
    have before : weightedSupportDegree Q w≤ W+s*(WF-(w-1)) := by
      simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF W 1 s fweight wg (by simpa using hwf)
    rw [eq,weightedSupportDegree_mul _ _ _ ln rn,weighted_locator,add_comm] at before
    exact before
  have order (i : I) : 2*(m-b)+3*s≤ lineOrd R' (x i) (y i) := by
    have o := (ordGE_iff proper _ _ _).mp (oR i)
    change 2*m+3*s≤ lineOrd Q (x i) (y i) at o
    have h := residual_line x reg b i (y i) Q R' rn eq
    split_ifs at h <;> omega
  refine ⟨R',E,rn,ycap,quotient_seed Q _ R' proper eq _ zcap,wp,order,
    ex.trans (Nat.mul_le_mul_right H (Finset.card_le_univ _)),?_⟩
  intro z hz P fits hp hfit onF load
  have original : BCHKSSubstitutionVanish.triEval Q z P=0 := by
    apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤ w) x y z P hp fc (decode (width q T) u)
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

noncomputable def degreeOne {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  (B6407LabelAlphabet.exceptions f).filter fun i =>
    seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0 = 0

theorem degreeOne_sub {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) :
    degreeOne f ⊆ B6407LabelAlphabet.exceptions f := Finset.filter_subset _ _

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


private theorem shifted_cubic40 (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 3).coeff 0=(D.gj 1).derivative.eval x := by
  rw [fibre_coeff,taylor_coeff_sum _ _ 6 _ (natDegree_map_le.trans_lt
    (D.f0_natDegree_le.trans_lt (by decide)))]
  have l := D.f0_coeff_odd 1
  change D.f0.coeff 3=(D.Bj 1).comp (X^2) at l
  have four : (4:K)=0 := by
    rw [show (4:K)=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
  have ten : (10:K)=0 := by
    rw [show (10:K)=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    show Nat.choose 0 3=0 by decide, show Nat.choose 1 3=0 by decide,
    show Nat.choose 2 3=0 by decide, show Nat.choose 3 3=1 by decide,
    show Nat.choose 4 3=4 by decide, show Nat.choose 5 3=10 by decide,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
    Nat.sub_self,pow_zero,mul_one,zero_add,add_zero,coeff_map,
    Polynomial.coe_evalRingHom,l,KerD45Data.gj,derivative_even_odd_char2]

theorem degreeOne_eq_native {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (clean : CubicJetsStable f z) :
    (degreeOne f).card = nativeDegreeOne d.D := by
  have hf : d.D.f0=evalZBiPoly (f.F.coeff 0) z := by
    rw [KerD45Data.f0,d.contact,evalZContact,coeff_map]
    rfl
  have test (i : I) :
      seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0 = 0 ↔
      (d.D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0 := by
    rw [←shifted_cubic40 d.D _ ((linePow u₀ u₁ q i).eval z),hf,←seedJet_specialize]
    exact ⟨fun h => by rw [h,eval_zero],clean i⟩
  unfold degreeOne B6407LabelAlphabet.exceptions nativeDegreeOne
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre,test,and_assoc]

theorem degreeOne_tail {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (i : I) (hi : i∈degreeOne f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 1 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^4*L := by
  obtain ⟨he,hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨two,bad⟩ := (Finset.mem_filter.mp he).2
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
  obtain ⟨L₀,deg₀,lc,form₀⟩ := B6407LabelFibre.tail_data f i bad
  rw [two] at deg₀ form₀
  change g=X^3*L₀ at form₀
  have h0c : L₀.coeff 0=0 := by
    unfold seedJet at hc
    rw [lineShift_coeff_zero] at hc
    change g.coeff 3=0 at hc
    rw [form₀,show (3:ℕ)=0+3 by decide] at hc
    simpa only [coeff_X_pow_mul] using hc
  let L := L₀.divX
  have hdiv : L₀=X*L := by
    simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
  have deg : L.natDegree≤1 := by
    rw [show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
    omega
  have form : g=X^4*L := by
    rw [form₀,hdiv,←mul_assoc,←pow_succ]
  have hn₀ : L₀≠0 := leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
  have hn : L≠0 := fun h => hn₀ (by rw [hdiv,h,mul_zero])
  have hs (b : ℕ) : (L.coeff b).natDegree≤ H :=
    by
      rw [show L=L₀.divX from rfl,coeff_divX]
      apply B6407LabelFibre.tail_seed_cap f i height bad L₀
      rw [two]
      exact form₀
  refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
  · have support (a b j : ℕ) (nz : c3 (L.map C : Fibre K) a b j≠0) :
        a=0 ∧ b≤1 ∧ j≤ H := by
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
    rw [ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]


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

import ProximityPrize.SubmissionBinaryLower.GradedShearOrdinateSupport6407
import ProximityPrize.SubmissionBinaryLower.MixedP64Capture6407
import ProximityPrize.SubmissionBinaryLower.HardAuxiliary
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
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB ∨ J+s≤JB)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (orders primaryOrder : I→ℕ) (reg : R→I) (bad : B→I) (regularDepth regularPrimary : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l<regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := GradedSlots w W s q T J d.natDegree (seedDegree d)→K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (gradedNative d w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := primaryRows.prod (regularRows.prod BRows)
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0<w := by omega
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
        (((r : R)→B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→K)×(ExceptionalRows B s JB T H exceptionalDepth→K)))+
        Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-4) d.natDegree (seedDegree d)→K) < Module.finrank K ((U×V)×C) := by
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
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB ∨ J+s≤JB)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (orders primaryOrder : I→ℕ) (reg : R→I) (bad : B→I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l<regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) :=
  interpolate_with_regular_depths hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
    (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
    cap fdeg ord exactOrd a L db hd hLne ha hL surplus

theorem interpolate {w W WF s q T H J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (orders primaryOrder : I→ℕ) (reg : R→I) (bad : B→I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l<regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤J+4*s →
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
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (orders primaryOrder : I→ℕ) (reg : R→I) (bad : B→I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (total : totalDegree F=5)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l<regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := TotalSlots w W s q T J→K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (B6407TotalDegree.extend w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := primaryRows.prod (regularRows.prod BRows)
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0<w := by omega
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
        (((r : R)→B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→K)×(ExceptionalRows B s JB T H exceptionalDepth→K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-5)→K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  have sz' : Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→K)×(ExceptionalRows B s JB T H exceptionalDepth→K)))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
          (J-totalDegree F)→K) < Module.finrank K ((U×V)×C) := by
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
    (cap : totalDegree G≤J) : (resultant F G 1 s).natDegree≤J+4*s := by
  apply B6402MissedFibres.resultant_ordinate_degree F G s J f0 f1
  intro j _ ne
  exact totalCap_coeff (totalDegree_le.mp cap) j ne

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

end Merged_MixedTotalInterpolation6407

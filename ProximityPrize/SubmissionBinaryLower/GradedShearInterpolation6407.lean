import ProximityPrize.SubmissionBinaryLower.GradedShearRank6407
import ProximityPrize.SubmissionBinaryLower.GradedShearCapture6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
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
    (GradedSlots w W s q T J a.natDegree (seedDegree a)→K) →ₗ[K] Global K w W s q T :=
  (nativeRead w W s q T).comp (gradedSource a w W s q T J)

attribute [local irreducible] gradedSource

theorem reconstructed_native {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1<w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K) :
    source q T (gradedNative a w W s q T J u)=gradedSource a w W s q T J u := by
  obtain ⟨gi,gs,gw,gm,_⟩ := gradedSource_bounds an ab w W s q T J hw u
  obtain ⟨v,e⟩ := source_spans (by omega : 0<w) _ gi gs gw gm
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
    (hw : 1<w) (hs : 1≤s) (hH : H≤T)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : CP K)
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a : R K) (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio a) F).natDegree=4)
    (surplus : GradedSurplus I a F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧
      (changedOrdinate (shearRatio a) (source q T u)).natDegree≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := GradedSlots w W s q T J a.natDegree (seedDegree a)→K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let L : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((gradedNative a w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→Tests m s b J (T+s*H)→K) :=
    LinearMap.pi (fun i => (equations F (x i) (y i) m b J (T+s*H)).comp
      ((gradedNative a w W s q T J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hw0 : 0<w := by omega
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
      Module.finrank K (Rows K (fun _ : I => m) s q T × (I→Tests m s b J (T+s*H)→K))+
        Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→K) <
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

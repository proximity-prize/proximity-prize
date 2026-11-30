import ProximityPrize.SubmissionBinaryLower.HomogeneousShearRank6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearMaps6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearCapture6407
import ProximityPrize.SubmissionBinaryLower.RectangularOrdinateCount6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.RegularLocator
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
import ProximityPrize.SubmissionBinaryLower.WitnessRootLoad
set_option Elab.async false

-- merged module HomogeneousShearInterpolate6407
section Merged_HomogeneousShearInterpolate6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate B6407RectangularOrdinateCount P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (cLiftZ cLiftZ_natDegree evalZContact_cLiftZ)
open B6407ScaledShearPullback
variable {I : Type*} [Fintype I]
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X



private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

noncomputable def shearNativeLM (a : K[X]) (w W s J : ℕ) :=
  (readLM w W s).comp (liftLM.comp (shearedSource a w W s J))

theorem reconstructed_source {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {w W s J : ℕ} (hw : 1<w) (u : ShearSlots w W s J a.natDegree→K) :
    source 0 0 (shearNativeLM a w W s J u)=cLiftZ (shearedSource a w W s J u) := by
  obtain ⟨inv,sl,wt,_⟩ := shearedSource_bounds an ab hw u
  let P := shearedSource a w W s J u
  obtain ⟨v,e⟩ := scalarSource_spans (by omega : 0<w) P inv sl wt (le_refl (ydeg P))
  let G := source 0 0 (extend w W s 0 0 (ydeg P) v)
  have sz : mixed 0 G≤0 := (source_bounds (by omega : 0<w) _).2.2.2
  have lift : cLiftZ P=G := by rw [←e]; exact seedfree_lift G sz
  change source 0 0 (B6402QuotientSpace.read w W s 0 0 (cLiftZ P))=cLiftZ P
  rw [lift]
  have rd : B6402QuotientSpace.read w W s 0 0 G=extend w W s 0 0 (ydeg P) v :=
    read_source (by omega : 0<w) _
  rw [rd]

def Budget (a : K[X]) (w W s J t m b n : ℕ) (F : ContactPoly K) : Prop :=
  n*(rankKerD m s+(b*(J+s-2*m+1)+b*(b-1)))+
    Fintype.card (ShearSlots w (W-wdeg w F) (s-1) (J-4) t) <
    Fintype.card (ShearSlots w W s J t)+n*rankKerD (m-2) (s-1)

theorem interpolate_homogeneous {w W WF s m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (a : K[X]) (an : a≠0) (ab : IsCoprime a a.derivative)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤0)
    (fc : KerDIdx w WF 1→K[X]) (F0 : ContactPoly K)
    (heq : cLiftZ F0=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (height : mixed 0 (cLiftZ F0)≤0)
    (lin : F0.natDegree=1) (fn : F0≠0) (fd : contactDeriv F0=0)
    (factorCap : (changedOrdinate (loc a.derivative / loc a) F0).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ j k,j+k=2 ∧ twCoeff (localized (x i) (y i) fc) j k≠0)
    (size : 2*m≤J+s) (bm : b≤m)
    (budget : Budget a w W s J a.natDegree m b (Fintype.card I) F0) :
    ∃ (u : ShearSlots w W s J a.natDegree→K)
      (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 0 0 0),
      u∉nativeBad a w W s J F0 ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width 0 0) (shearNativeLM a w W s J u))-
        localized (x i) (y i) fc*multiplier (decode (localWidth 0 0) (v i))) m) ∧
      (∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((phi (cLiftZ F0) (x i) (y i) (shearNativeLM a w W s J u)).coeff j).coeff (2*l)=0) := by
  classical
  let U := ShearSlots w W s J a.natDegree→K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 0 0 0
  let L : (U×V)→ₗ[K](Global K w W s 0 0×V) :=
    ((shearNativeLM a w W s J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→Tests m s b J 0→K) :=
    LinearMap.pi (fun i => (equations (cLiftZ F0) (x i) (y i) m b J 0).comp
      ((shearNativeLM a w W s J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hw0 : 0<w := by omega
  have hfc := heq ▸ height
  have unique : ∀ uv,rows uv=0 → out uv=0 → uv=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (shearNativeLM a w W s J u,v)=0 := congrArg Prod.fst hz
    change u=0 at hu
    have zu : shearNativeLM a w W s J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw0 hs (by simp) hy hfc ord exactOrd
      (shearNativeLM a w W s J u,v) p zu
    simp [hu,zv]
  obtain ⟨co,inj⟩ := nativeBad_inj an ab w W s J hw F0 fn lin fd factorCap
  have seeds0 (m s : ℕ) : Fintype.card (Seeds m s 0 0)=rankKerD m s := by
    simpa only [zero_mul,add_zero,zero_add,mul_one] using
      B6402Moments.local_dim m s 0 0 (by simp)
  have surplus :
      Fintype.card I*(Fintype.card (Seeds m s 0 0)+Fintype.card (Tests m s b J 0))+
        Fintype.card (ShearSlots w (W-wdeg w F0) (s-1) (J-4) a.natDegree) <
      Fintype.card (ShearSlots w W s J a.natDegree)+Fintype.card I*Fintype.card (Seeds (m-2) (s-1) 0 0) := by
    rw [seeds0,seeds0,card_tests m s b J 0 size bm]
    unfold Budget at budget
    simpa only [Nat.zero_add,Nat.mul_one] using budget
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s 0 0 × (I→Tests m s b J 0→K))+
        Module.finrank K (ShearSlots w (W-wdeg w F0) (s-1) (J-4) a.natDegree→K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id,Nat.sub_zero,Nat.succ_sub_succ_eq_sub] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_bad rows out _ co inj unique sz
  let aa := shearNativeLM a w W s J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (aa,v)=0 := congrArg Prod.fst hz
  refine ⟨u,v,hout,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw0 hs (by simp) hy hfc (aa,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations (cLiftZ F0) (x i) (y i) m b J (0+s*0) aa=0 := congrFun he i
    exact tests_zero (cLiftZ F0) (x i) (y i) m b J 0 hw0 (hy i) height aa hu l j hl lo hi

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearInterpolate6407

-- merged module HomogeneousShearProper6407
section Merged_HomogeneousShearProper6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402QuotientSpace
open B6402MixedDegree B6402SeedCoordinates B6407RectangularOrdinate
open B6401FactorBound (cLiftZ cLiftZ_natDegree evalZContact_cLiftZ)
open B6407ScaledShearPullback (lift_weight)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field

theorem proper_homogeneous {w W s J : ℕ} (hw : 1<w) (a : K[X])
    (an : a≠0) (ab : IsCoprime a a.derivative) (F : ContactPoly K)
    (irr : Irreducible (cLiftZ F)) (irrK : Irreducible (liftCRat (cLiftZ F)))
    (lin : F.natDegree=1)
    (capF : (changedOrdinate (algebraMap K[X] (RatFunc K) a.derivative /
      algebraMap K[X] (RatFunc K) a) F).natDegree=4)
    (u : ShearSlots w W s J a.natDegree→K) (out : u∉nativeBad a w W s J F) :
    let G := source 0 0 (shearNativeLM a w W s J u)
    resultant (cLiftZ F) G 1 s≠0 ∧ (resultant (cLiftZ F) G 1 s).natDegree≤J+4*s := by
  let G := source 0 0 (shearNativeLM a w W s J u)
  have shape : G=cLiftZ (shearedSource a w W s J u) := reconstructed_source an ab hw u
  have fsl : (cLiftZ F).natDegree=1 := by rw [cLiftZ_natDegree,lin]
  have gs := (source_bounds (by omega : 0<w) (shearNativeLM a w W s J u)).2.1
  have evalG : evalZContact G 0=shearedSource a w W s J u := by rw [shape,evalZContact_cLiftZ]
  have gn : G≠0 := by
    intro zz
    apply out
    change shearedSource a w W s J u∈LinearMap.range (LinearMap.mulLeft K F)
    refine ⟨0,?_⟩
    rw [←evalG,zz]
    simp [evalZContact]
  refine ⟨?_,?_⟩
  · apply resultant_ne_zero_of_not_dvd (cLiftZ F) G 1 s irrK fsl (by decide) gs gn
    intro div
    obtain ⟨H,e⟩ := B6402Cofactor.true_polynomial_multiple irr (by rw [fsl]; decide) div
    apply out
    change shearedSource a w W s J u∈LinearMap.range (LinearMap.mulLeft K F)
    refine ⟨evalZContact H 0,?_⟩
    change F*evalZContact H 0=shearedSource a w W s J u
    rw [←evalG,e]
    rw [show evalZContact (cLiftZ F*H) 0=evalZContact (cLiftZ F) 0*evalZContact H 0 by
      unfold evalZContact; exact Polynomial.map_mul _, evalZContact_cLiftZ]
  · obtain ⟨_,sl,_,cap⟩ := shearedSource_bounds an ab hw u
    have h := native_resultant_cap _ F (shearedSource a w W s J u) s J lin sl capF.le
      ((changedOrdinate_cap _ _ _).mpr cap)
    change (resultant (cLiftZ F) G 1 s).natDegree≤_
    rw [shape]
    let M : BiPoly K→+*BiPoly (Polynomial K) :=
      Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K→+*Polynomial K))
    change (resultant (F.map M) ((shearedSource a w W s J u).map M) 1 s).natDegree≤_
    rw [resultant_map_map]
    exact natDegree_map_le.trans h

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearProper6407

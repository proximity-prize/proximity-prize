import ProximityPrize.SubmissionBinaryLower.MixedRegularTests6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearRank6407
import ProximityPrize.SubmissionBinaryLower.P64C6Res
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6407HomogeneousShear
open B6407ScaledShearPullback (exists_outside_bad)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

def mixedBudget (w W WF s J t : ℕ) (m k b : I→ℕ) : Prop :=
  (∑ i,rankKerD (m i) s)+(∑ i,testCount (J+4*s) (ord (m i) (k i) s) (b i))+
    Fintype.card (ShearSlots w (W-WF) (s-1) (J-4) t) <
    Fintype.card (ShearSlots w W s J t)+∑ i,rankKerD (m i-k i) (s-1)

theorem interpolate_mixed {w W WF s J : ℕ}
    (hw : 1<w) (hs : 1≤s) (a : K[X]) (an : a≠0) (ab : IsCoprime a a.derivative)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤0)
    (m k b : I→ℕ) (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly K)
    (heq : constLift F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (lin : F.natDegree=1) (fn : F≠0) (fd : contactDeriv F=0) (wt : wdeg w F=WF)
    (factorCap : (changedOrdinate (loc a.derivative / loc a) F).natDegree=4)
    (ordF : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ j l,j+l=k i ∧ twCoeff (localized (x i) (y i) fc) j l≠0)
    (budget : mixedBudget w W WF s J a.natDegree m k b) :
    ∃ (u : ShearSlots w W s J a.natDegree→K) (v : Aux K m k s 1 0 0 0),
      u∉nativeBad a w W s J F ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width 0 0) (extendedNativeLM a w W s J u))-
        localized (x i) (y i) fc*multiplier (decode (localWidth 0 0) (v i))) (m i)) ∧
      (∀ i,∀ l<b i,∀ j,ord (m i) (k i) s≤2*l+j → j≤J+4*s →
        ((phi (constLift F) (x i) (y i) (extendedNativeLM a w W s J u)).coeff j).coeff (2*l)=0) := by
  let U := ShearSlots w W s J a.natDegree→K
  let V := Aux K m k s 1 0 0 0
  let B : (U×V)→ₗ[K](Global K w W s 0 0×V) :=
    ((extendedNativeLM a w W s J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary m k x y fc).comp B
  let Extra := (i : I) → MixedTests (J+4*s) (ord (m i) (k i) s) (b i)→K
  let extraRows : (U×V)→ₗ[K]Extra := LinearMap.pi fun i =>
    (mixedEquations (constLift F) (x i) (y i) J (ord (m i) (k i) s) (b i)).comp
      ((extendedNativeLM a w W s J).comp (LinearMap.fst K U V))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hw0 : 0<w := by omega
  have height := constLift_mixed F
  have hfc := heq ▸ height
  have unique : ∀ uv,rows uv=0 → out uv=0 → uv=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary m k x y fc (extendedNativeLM a w W s J u,v)=0 := congrArg Prod.fst hz
    change u=0 at hu
    have zu : extendedNativeLM a w W s J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux m k x y fc hw0 hs (by simp) hy hfc ordF exactOrd
      (extendedNativeLM a w W s J u,v) p zu
    simp [hu,zv]
  obtain ⟨co,inj⟩ := nativeBad_inj an ab w W s J hw F fn lin fd factorCap
  have seeds0 (m s : ℕ) : Fintype.card (Seeds m s 0 0)=rankKerD m s := by
    simpa only [zero_mul,add_zero,zero_add,mul_one] using B6402Moments.local_dim m s 0 0 (by simp)
  have surplus : Module.finrank K (Rows K m s 0 0 × Extra)+
      Module.finrank K (ShearSlots w (W-wdeg w F) (s-1) (J-4) a.natDegree→K) <
      Module.finrank K (U×V) := by
    simp only [Rows,Extra,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Nat.sub_zero,seeds0,card_mixedTests,wt]
    exact budget
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_bad rows out _ co inj unique surplus
  let aa := extendedNativeLM a w W s J u
  have hp : primary m k x y fc (aa,v)=0 := congrArg Prod.fst hz
  refine ⟨u,v,hout,?_,?_⟩
  · exact kernel_contact m k x y fc hw0 hs (by simp) hy hfc (aa,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : mixedEquations (constLift F) (x i) (y i) J (ord (m i) (k i) s) (b i) aa=0 := congrFun he i
    exact mixed_tests_zero _ _ _ _ _ _ hw0 (hy i) height aa hu l j hl lo hi

theorem padded_proper (F G : ContactPoly K) (s : ℕ) (irr : Irreducible F)
    (lin : F.natDegree=1) (g : G.natDegree≤s) (notDvd : ¬F∣G) :
    resultant F G 1 s≠0 := by
  have h₀ := P64C6Res.resultant_ne_zero_of_irreducible F G irr (by omega) notDvd
  rw [lin] at h₀
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le g
  rw [e,resultant_add_right_deg _ _ _ _ k le_rfl]
  have nz : F.coeff 1≠0 := by
    rw [←lin,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr irr.ne_zero
  exact mul_ne_zero (pow_ne_zero _ nz) h₀

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

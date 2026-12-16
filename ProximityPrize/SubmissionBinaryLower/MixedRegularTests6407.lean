import ProximityPrize.SubmissionBinaryLower.MixedRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDimension6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
set_option Elab.async false

-- merged module MixedRegularSource6407
section Merged_MixedRegularSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp
open B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem
open B6407HomogeneousShear
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

section Map
variable {A B : Type*} [CommRing A] [CommRing B]

noncomputable def mapCPoly (f : A→+*B) : ContactPoly A→+*ContactPoly B :=
  mapRingHom (mapRingHom (mapRingHom f))

theorem mapCPoly_contact (f : A→+*B) (P : ContactPoly A) :
    mapCPoly f (contactDeriv P)=contactDeriv (mapCPoly f P) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  simp only [mapCPoly,coe_mapRingHom,coeff_map,coeff_contactDeriv,coeff_add,coeff_dXBi,coeff_derivative,
    map_add,map_mul,map_natCast,map_one]
  cases k with
  | zero => simp
  | succ k =>
    simp [coeff_derivative]
    rw [←coeff_map,Polynomial.map_mul]
    congr 2
    simp

theorem mapCPoly_weight (f : A→+*B) (inj : Function.Injective f) (w : ℕ) (P : ContactPoly A) :
    wdeg w (mapCPoly f P)=wdeg w P := by
  have c (k j i : ℕ) : (((mapCPoly f P).coeff k).coeff j).coeff i=f (((P.coeff k).coeff j).coeff i) := by
    simp only [mapCPoly,coe_mapRingHom,coeff_map]
  apply Nat.le_antisymm
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i ne
    rw [c] at ne
    exact (wdeg_le_iff _ _ _).mp le_rfl _ _ _ (fun z => ne (z ▸ map_zero f))
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i ne
    apply (wdeg_le_iff _ _ _).mp le_rfl k j i
    rw [c]
    exact fun z => ne (inj (z.trans (map_zero f).symm))

theorem mapCPoly_slope (f : A→+*B) (inj : Function.Injective f) (F : ContactPoly A) :
    (mapCPoly f F).natDegree=F.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ inj)) _

theorem mapCPoly_coeff_degree (f : A→+*B) (inj : Function.Injective f) (F : ContactPoly A) (k : ℕ) :
    ((mapCPoly f F).coeff k).natDegree=(F.coeff k).natDegree := by
  rw [mapCPoly,coe_mapRingHom,coeff_map]
  exact natDegree_map_eq_of_injective (Polynomial.map_injective _ inj) _

end Map

section Seed
variable {K : Type} [Field K] [CharP K 2]

noncomputable abbrev constLift : ContactPoly K→+*ContactPoly (Polynomial K) := mapCPoly Polynomial.C

theorem constLift_spec (P : ContactPoly K) (z : K) : evalZContact (constLift P) z=P := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  simp [constLift,mapCPoly,evalZContact,coeff_map]

theorem constLift_mixed (P : ContactPoly K) : mixed 0 (constLift P)≤0 := by
  apply (mixed_le_iff _ _ _).mpr
  intro k j i _
  simp [constLift,mapCPoly,coeff_map]

noncomputable def constLiftLM : ContactPoly K→ₗ[K]ContactPoly (Polynomial K) where
  toFun := constLift
  map_add' _ _ := map_add constLift _ _
  map_smul' r p := by
    apply Polynomial.ext
    intro k
    apply Polynomial.ext
    intro j
    apply Polynomial.ext
    intro i
    simp only [constLift,mapCPoly,coe_mapRingHom,coeff_map,AddMonoidAlgebra.coeff_smul_apply]
    simp [Polynomial.smul_eq_C_mul,C_mul,smul_eq_mul]

noncomputable def readZeroLM (w W s : ℕ) :
    ContactPoly (Polynomial K)→ₗ[K]Global K w W s 0 0 where
  toFun  := B6402QuotientSpace.read w W s 0 0
  map_add' _ _ := by funext i; simp [B6402QuotientSpace.read,coord]
  map_smul' _ _ := by funext i; simp [B6402QuotientSpace.read,coord,Polynomial.coeff_smul]

noncomputable def extendedNativeLM (a : K[X]) (w W s J : ℕ) :=
  (readZeroLM w W s).comp (constLiftLM.comp (shearedSource a w W s J))

theorem source_reconstructed {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {w W s J : ℕ} (hw : 1<w) (u : ShearSlots w W s J a.natDegree→K) :
    source 0 0 (extendedNativeLM a w W s J u)=constLift (shearedSource a w W s J u) := by
  let P := shearedSource a w W s J u
  obtain ⟨di,sl,wt,_⟩ := shearedSource_bounds an ab hw u
  have inv : contactDeriv (constLift P)=0 := by
    rw [←mapCPoly_contact,di,map_zero]
  have sl' : (constLift P).natDegree≤s := (mapCPoly_slope _ C_injective P).le.trans sl
  have wt' : wdeg w (constLift P)≤W := (mapCPoly_weight _ C_injective w P).le.trans wt
  obtain ⟨v,e⟩ := source_spans (show 0<w by omega) _ inv sl' wt' (constLift_mixed P)
  change source 0 0 (B6402QuotientSpace.read w W s 0 0 (constLift P))=constLift P
  rw [←e,read_source (show 0<w by omega)]

end Seed

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

end Merged_MixedRegularSource6407

-- merged module MixedRegularTests6407
section Merged_MixedRegularTests6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [CharP K 2]

def testWidth (D ord l : ℕ) : ℕ := D+1-(ord-2*l)
abbrev MixedTests (D ord b : ℕ) := Σ l : Fin b, Fin (testWidth D ord l.val)

def testCount (D ord b : ℕ) : ℕ := ∑ l∈Finset.range b,testWidth D ord l

theorem card_mixedTests (D ord b : ℕ) : Fintype.card (MixedTests D ord b)=testCount D ord b := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (testWidth D ord) b


variable {w W s : ℕ}

noncomputable def mixedEquations (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (J o b : ℕ) : Global K w W s 0 0→ₗ[K](MixedTests (J+4*s) o b→K) where
  toFun u l := c3 (phi F x y u) (2*l.1.val) ((o-2*l.1.val)+l.2.val) 0
  map_add' u v := by funext l; simp only [phi_add,c3_add,Pi.add_apply]
  map_smul' a u := by funext l; simp only [phi_smul,c3_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

theorem mixed_tests_zero (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (J o b : ℕ)
    (hw : 0<w) (hy : y.natDegree≤0) (hf : mixed 0 F≤0) (u : Global K w W s 0 0)
    (hu : mixedEquations F x y J o b u=0)
    (i j : ℕ) (hi : i<b) (low : o≤2*i+j) (high : j≤J+4*s) :
    ((phi F x y u).coeff j).coeff (2*i)=0 := by
  ext l
  have lb : o-2*i≤j := by omega
  have jb : j-(o-2*i)<testWidth (J+4*s) o i := by unfold testWidth; omega
  by_cases h : l=0
  · subst l
    have hz := congrFun hu (⟨⟨i,hi⟩,⟨j-(o-2*i),jb⟩⟩ : MixedTests (J+4*s) o b)
    change (((phi F x y u).coeff ((o-2*i)+(j-(o-2*i)))).coeff (2*i)).coeff 0=0 at hz
    simpa only [Nat.add_sub_of_le lb,coeff_zero] using hz
  · rw [coeff_zero]
    by_contra hn
    have hr := resultant_weight F (source 0 0 u) 0 0 0 s hf (source_bounds hw u).2.2.2
    have hwgt := P64C6Weights.lineShift_weight _ x y 0 (0+s*0) hr hy (2*i) j l hn
    simp only [zero_mul,mul_zero,zero_add,add_zero,one_mul] at hwgt
    omega

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

end Merged_MixedRegularTests6407

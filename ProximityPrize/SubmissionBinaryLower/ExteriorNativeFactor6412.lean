import ProximityPrize.SubmissionBinaryLower.ExteriorNativeCapture6412
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeChart6411
import ProximityPrize.SubmissionBinaryLower.ExteriorTestsToLocator6411
import ProximityPrize.SubmissionBinaryLower.ExteriorFamilyPayment6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem B6402LocatorDivision B6407MixedRegular
open B6407MixedGradedShear B6407ZeroMiddleHybrid B6401Params B6402HardFactor B6407NativeLabelAssembly
open ReceiverExteriorJets6411
open scoped Classical
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index

private theorem exterior_factorization6411 (r:K[X]) (mon:r.Monic)
    (simple:∀ x:L,(r.map jK).rootMultiplicity x ≤ 1) :
    r.map jK=∏ x∈(r.map jK).roots.toFinset,(X-C x) := by
  classical
  let p:=r.map jK
  have nd:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
    intro x
    rw [count_roots];exact simple x)
  change p=(p.roots.toFinset.val.map (fun x:L=>X-C x)).prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
  exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)

private theorem shift_chart_spatial6411 (x:L) (Q:BiPoly (Polynomial K)) (n j:ℕ) :
    ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n=
    ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n := by
  apply Polynomial.ext
  intro l
  rw [exterior_shift_coord6411]
  rw [coeff_map]
  change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
  exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm

/-- Low imposed tests, free high jets, and native regularity produce a full even power on the
entire resultant with only K-valued imposed tests. -/
theorem native_exterior_factor641112 {u₀ u₁ : I→K} {q : ℕ} (p:Plan) (f:Model u₀ u₁ q)
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (mid:(f.F.coeff 1).coeff 2=0)
    (ρ:K[X]) (mon:ρ.Monic) (simple:∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1)
    (root:∀ x:L,(ρ.map jK).eval x=0 →
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (den.map (Polynomial.mapRingHom jK)).eval (C x)=0) :
    NativeExteriorFactor641112 p f den ρ := by
  classical
  intro u cap tests
  let W:=spatialCap12 p f+1024*ρ.natDegree
  let T:=q*p.seed
  let G:=source q T u
  let Q:=resultant f.F G 1 p.s
  let e:=Polynomial.mapRingHom jK
  let FL:=mapCPoly e f.F
  let sourceL:=mapCPoly e G
  have ci:=source_bounds (wY:=wY) (by decide) u
  have lin : FL.natDegree ≤ 1 := by
    dsimp only [FL,mapCPoly,Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans f.slope.le
  have dg : sourceL.natDegree ≤ p.s := by
    dsimp only [sourceL,mapCPoly,Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans ci.2.1
  have invF : contactDeriv FL=0:=by rw [←mapCPoly_contact,f.invariant,map_zero]
  have invG : contactDeriv sourceL=0:=by
    change contactDeriv (mapCPoly e G)=0
    rw [←mapCPoly_contact,show contactDeriv G=0 from ci.1,map_zero]
  have equiv : resultant FL sourceL 1 p.s=liftExterior6411 jK Q := by
    exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 p.s
      (liftExterior6411 jK)
  have rn : ρ.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset (exterior_factorization6411 ρ mon simple) 512
  intro x hx
  have z : (ρ.map jK).eval x=0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨un,van⟩:=root x z
  have regular : ¬C ((X:L[X][X])-C (C x))∣FL.coeff 1 := by
    intro hyp
    rw [C_dvd_iff_dvd_coeff] at hyp
    have div := hyp 0
    have zz:=dvd_iff_isRoot.mp div
    apply un
    change ((FL.coeff 1).coeff 0).eval (C x)=0 at zz
    simpa only [FL,mapCPoly,Polynomial.coe_mapRingHom,coeff_map,e] using zz
  have high:=source_exterior_high6411 jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
    wY W p.s q T p.J (by decide) u cap
  let QL:=resultant FL sourceL 1 p.s
  rw [←equiv]
  apply B6402RegularLocator.locator_of_tests FL sourceL x 0 512 p.s QL.natDegree 0 lin dg invF invG regular
  · change QL.natDegree ≤ QL.natDegree+4*p.s;omega
  · intro i j h;omega
  · intro i hi j _ _
    rw [equiv]
    by_cases low:j ≤ p.J+3*p.s+8*i
    · exact exteriorTests_low6411 jK f.F ρ mon 512 p.J u (by decide) le_rfl tests z hi low
    · rw [shift_chart_spatial6411]
      exact high (2*i) j (by omega)

#print axioms native_exterior_factor641112
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

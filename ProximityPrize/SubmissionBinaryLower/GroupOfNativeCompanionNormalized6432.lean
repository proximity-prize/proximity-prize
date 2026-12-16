import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407

-- Source unit MixedGradedCapture6407.lean
section UnitOfMixedGradedCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [Fintype R]

def resultantOrder (m k s : ℕ) : ℕ := if k=0 then 2*m-s else 2*m+s*(2*k-1)

/-- Native capture for mixed primary and miss powers. Regular order-two
misses use the tested slope resultant. Exceptional misses use the local
polynomial remainder and can have a different exponent at each site. -/
theorem capture_from_ordered_solution {w W WF s q T H J : ℕ}
    (hw : 1< w) (hs : 1≤ s)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I) (ex : E→ I)
    (k m b : I→ℕ) (br regularPrimary : R→ℕ) (be er : E→ℕ)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (testOrder : ∀ r,2*regularPrimary r+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s)
    (regForm : ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))))
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→ Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ excluded : Finset K,excluded.card≤ Fintype.card R*H ∧
      (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
      (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
      ∀ z∉excluded,∀ P : K[X],P.natDegree≤ w → evalContact (evalZContact F z) P=0 →
        W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
        triEval (resultant F (source q T u) 1 s) z P=0 := by
  classical
  let G := source q T u
  let Q := resultant F G 1 s
  have hw0 : 0< w := by omega
  obtain ⟨Gi,Gs,Gw,Gz⟩ := source_bounds hw0 u
  have Ftop : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have ordR (i : I) : OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    have p := ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
    simpa only [G,source,resultantOrder] using p
  have regOrd (r : R) : OrdGE Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s) := by
    intro a j small
    exact ordR (reg r) a j (small.trans_le (testOrder r))
  obtain ⟨excluded,count,safe⟩ := B6402RegularExceptions.excluded F q H height
    (fun r : R => x (reg r)) Finset.univ
    (fun r _ => B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
  have loc (r : R) : C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q := by
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
    omega
  refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
  intro z hz P pd onF load
  let n (i : I) := if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
  have pow (i : I) : (X-C (x i))^(n i)∣evalContact (evalZContact G z) P := by
    by_cases h : P.eval (x i)=(y i).eval z
    · simp only [n,ite_eq_left h]
      exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
        (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
    simp only [n,ite_eq_right h]
    by_cases d : b i=0
    · simp [d]
    rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
    · have dep : br r=b (reg r) := dR.trans (congrArg b hr).symm
      rw [←hr,←dep]
      exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
        slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
    · have dep : be r=b (ex r) := dE.trans (congrArg b hr).symm
      rw [←hr,←dep]
      exact B6402MissWitness.exceptional_miss (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
        (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
  have dG := natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
    (B6402WitnessRootLoad.specialize_degree w W G Gw z)
  have vanish := B6407MixedRegular.zero_of_root_orders x _ n pow (dG.trans_lt load)
  exact triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish

theorem capture_from_solution {w W WF s q T H J : ℕ}
    (hw : 1< w) (hs : 1≤ s)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I) (ex : E→ I)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j → j≤ J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→ Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ excluded : Finset K,excluded.card≤ Fintype.card R*H ∧
      (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
      (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
      ∀ z∉excluded,∀ P : K[X],P.natDegree≤ w → evalContact (evalZContact F z) P=0 →
        W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
        triEval (resultant F (source q T u) 1 s) z P=0 := by
  have hw0 : 0< w := by omega
  have testOrder (r : R) : 2*m (reg r)+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s := by
    rw [kreg r]
    simp only [resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
  have regForm (r : R) : ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))) := by
    have h := ord (reg r)
    rw [kreg r] at h
    simpa only [B6402RegularWitness.top F _ _ quartic.le] using
      B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
  exact capture_from_ordered_solution hw hs x y reg ex k m b br (fun r => m (reg r)) be er mark
    fc F heq height irr slope inv quartic ord testOrder regForm regF
    u v proper qcap primary regTests L exForm exTests

end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfMixedGradedCapture6407

-- Source unit NativePlaneLabels6407.lean
section UnitOfNativePlaneLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6407Table4Common B6402HardFactor
open BCHKSSubstitutionVanish B6401PointSurplus B6407TangentInterpolation
open B6407HybridP64 (A BadOn6407 arklibBoundPowQ)
open B6401FactorBound (PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private lemma syzygy_prop_of_minor_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2 : R}
    (h11 : p1 * P1 + c1 * C1 + b1 * B1 = 0) (h12 : p1 * P2 + c1 * C2 + b1 * B2 = 0)
    (h21 : p2 * P1 + c2 * C1 + b2 * B1 = 0) (h22 : p2 * P2 + c2 * C2 + b2 * B2 = 0)
    (hΔ : C1 * B2 + C2 * B1 ≠ 0) :
    p1 * c2 = p2 * c1 ∧ p1 * b2 = p2 * b1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have hc1 : c1 * (C1 * B2 + C2 * B1) = p1 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h11 + B1 * h12 - (p1 * (P1 * B2 + P2 * B1) + b1 * B1 * B2) * h2
  have hc2 : c2 * (C1 * B2 + C2 * B1) = p2 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h21 + B1 * h22 - (p2 * (P1 * B2 + P2 * B1) + b2 * B1 * B2) * h2
  have hb1 : b1 * (C1 * B2 + C2 * B1) = p1 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h11 + C1 * h12 - (p1 * (P1 * C2 + P2 * C1) + c1 * C1 * C2) * h2
  have hb2 : b2 * (C1 * B2 + C2 * B1) = p2 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h21 + C1 * h22 - (p2 * (P1 * C2 + P2 * C1) + c2 * C1 * C2) * h2
  constructor
  · apply mul_right_cancel₀ hΔ
    calc p1 * c2 * (C1 * B2 + C2 * B1) = p1 * (c2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * B2 + P2 * B1)) := by rw [hc2]
      _ = p2 * (p1 * (P1 * B2 + P2 * B1)) := by ring
      _ = p2 * (c1 * (C1 * B2 + C2 * B1)) := by rw [← hc1]
      _ = p2 * c1 * (C1 * B2 + C2 * B1) := by ring
  · apply mul_right_cancel₀ hΔ
    calc p1 * b2 * (C1 * B2 + C2 * B1) = p1 * (b2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * C2 + P2 * C1)) := by rw [hb2]
      _ = p2 * (p1 * (P1 * C2 + P2 * C1)) := by ring
      _ = p2 * (b1 * (C1 * B2 + C2 * B1)) := by rw [← hb1]
      _ = p2 * b1 * (C1 * B2 + C2 * B1) := by ring

/-- In char 2, if a `3 × 3` matrix has determinant `0`, then the cofactor vector of any two rows `(r1, r2)`
annihilates all 3 rows! -/
private lemma char2_det3_cofactor_syzygy {R : Type*} [CommRing R] [CharP R 2]
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 : R)
    (hdet : P0 * C1 * B2 + C0 * B1 * P2 + B0 * P1 * C2 + P2 * C1 * B0 + C2 * B1 * P0 + B2 * P1 * C0 = 0) :
    let P : Fin 3 → R := ![P0, P1, P2]
    let C : Fin 3 → R := ![C0, C1, C2]
    let B : Fin 3 → R := ![B0, B1, B2]
    ∀ r1 r2 j : Fin 3,
      (C r1 * B r2 + C r2 * B r1) * P j +
      (P r1 * B r2 + P r2 * B r1) * C j +
      (P r1 * C r2 + P r2 * C r1) * B j = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  intro P C B r1 r2 j
  by_cases h12 : r1 = r2
  · subst h12; simp only [CharTwo.add_self_eq_zero, zero_mul, add_zero]
  · by_cases hj1 : j = r1
    · rw [hj1]
      linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]
        linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
      · fin_cases r1 <;> fin_cases r2 <;> fin_cases j <;>
          try (exfalso; first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
        all_goals (dsimp [P, C, B]; linear_combination hdet)

private lemma char2_det3_eq_sum {R : Type*} [CommRing R] [CharP R 2] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 +
      M 2 0 * M 1 1 * M 0 2 + M 2 1 * M 1 2 * M 0 0 + M 2 2 * M 1 0 * M 0 1 := by
  rw [Matrix.det_fin_three]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination -(M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0) * h2

private theorem native_minor_exists (D : KerD45Data)
    (load : 2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i) :
    ∃ j : Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0 := by
  by_contra! h
  have h2ne : D.Bj 2 ≠ 0 ∨ D.Cj 2 ≠ 0 := by
    by_contra! hall
    apply D.g2_ne_zero
    unfold KerD45Data.gj
    rw [hall.1,hall.2,Polynomial.zero_comp,mul_zero,add_zero]
  let g := EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
  have hg_ne : g≠0 := by
    intro hz
    have e := EuclideanDomain.gcd_eq_zero_iff.mp hz
    exact h2ne.elim (fun x => x e.1) (fun x => x e.2)
  obtain ⟨c,hc⟩ := EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
  have ne : c≠0 ∨ b≠0 := by
    rcases h2ne with hB|hC
    · left; intro z; exact hB (by rw [hc,z,mul_zero])
    · right; intro z; exact hC (by rw [hb,z,mul_zero])
  have cop : ∀ d : K[X],d∣c → d∣b → IsUnit d := by
    intro d dc db
    have d1 : g*d∣D.Bj 2 := by rw [hc]; exact mul_dvd_mul_left g dc
    have d2 : g*d∣D.Cj 2 := by rw [hb]; exact mul_dvd_mul_left g db
    obtain ⟨v,hv⟩ := EuclideanDomain.dvd_gcd d1 d2
    exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ hg_ne (by
      calc g*(d*v)=g*d*v := by ring
        _=g := hv.symm
        _=g*1 := (mul_one g).symm)⟩
  have syz : ∀ j : Fin 3,c*D.Cj j+b*D.Bj j=0 := by
    intro j
    apply mul_left_cancel₀ hg_ne
    rw [mul_zero]
    calc
      _=(g*c)*D.Cj j+(g*b)*D.Bj j := by ring
      _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j := by rw [←hc,←hb]; ring
      _=0 := h j
  exact B6407QuarticPencil.zero_first_impossible D load ne cop syz

private theorem coordinate_cap {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (seed : wYZ q f.F≤1902) :
    ∀ e : KerDIdx wY f.WF 1,(f.fc e).natDegree≤1902 := by
  intro e
  by_cases nz : f.fc e=0
  · simp [nz]
  have h := coord_wYZ_le_of_wYZ_ne (by decide : 0< wY) f.fc
    (show wYZ q (∑ e,cC (f.fc e)*kerDBasisPoly e.1)≤1902 by rw [←f.eq]; exact seed) e nz
  omega

/-- On the tested determinant/fit branch, all escaping specializations come
from one generic linear equation. Its cost and the minor drops are bounded
independently of the number of witnesses. -/
theorem remove_escapes {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (d : ∀ z∈S,NativeAt f z (P z) (Az z))
    (detLoad : 3*f.WF-8*wY+1<2*(∑ i : I,KerD45Data.detOrd (f.k i)))
    (representative : ∃ (z : K) (hz : z∈S),2*(d z hz).D.W_F-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i)
    (pd : ∀ z∈S,(P z).natDegree≤ wY)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    ∃ E : Finset K,E.card≤20000000000*q ∧
      ∀ z (hz : z∈S),z∉E → ¬EscapeUZero (d z hz).D := by
  classical
  let MZ : Matrix (Fin 3) (Fin 3) (K[X][X]) := Matrix.of fun j c =>
    match c with
    | ⟨0,_⟩ => PjZ f.fc j
    | ⟨1,_⟩ => CjZ f.fc j
    | ⟨2,_⟩ => BjZ f.fc j
  have cc := coordinate_cap f seed
  have pmap (z : K) (hz : z∈S) (j : Fin 3) :=
    map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have cmap (z : K) (hz : z∈S) (j : Fin 3) :=
    map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have bmap (z : K) (hz : z∈S) (j : Fin 3) :=
    map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have mmap (z : K) (hz : z∈S) : MZ.det.map (evalRingHom z)=(d z hz).D.detM := by
    rw [←Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
    unfold KerD45Data.detM KerD45Data.coeffMat
    congr 1
    apply Matrix.ext
    intro i j
    fin_cases j
    · exact pmap z hz i
    · exact cmap z hz i
    · exact bmap z hz i
  have allDet (z : K) (hz : z∈S) : (d z hz).D.detM=0 := by
    apply B6407QuarticPencil.det_excess
    rwa [(d z hz).weight,(d z hz).orders]
  by_cases det : MZ.det≠0
  · have cap (a : ℕ) : (MZ.det.coeff a).natDegree≤3*1902 := by
      rw [Matrix.det_apply,finsetSum_coeff]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
      dsimp only [Function.comp_apply]
      have sm (v : ℤˣ) (p : K[X][X]) : ((v•p).coeff a).natDegree≤(p.coeff a).natDegree := by
        rw [Units.smul_def]
        rcases Int.units_eq_one_or v with rfl|rfl <;> simp
      refine (sm _ _).trans ?_
      refine (degZ_prod_poly_le Finset.univ (fun i => MZ (σ i) i) 1902 (fun i _ b => ?_) a).trans (by simp)
      dsimp only [MZ,Matrix.of_apply]
      fin_cases i
      · exact degZ_PjZ_le f.fc cc _ b
      · exact degZ_CjZ_le f.fc cc _ b
      · exact degZ_BjZ_le f.fc cc _ b
    have cnt := card_evalZ_poly_eq_zero_le MZ.det det cap S
    have same : (S.filter fun z => MZ.det.map (evalRingHom z)=0)=S := by
      ext z
      simp only [Finset.mem_filter,and_iff_left_iff_imp]
      intro hz
      exact (mmap z hz).trans (allDet z hz)
    rw [same] at cnt
    exact ⟨S,by omega,fun z hz hn => (hn hz).elim⟩
  have detZ : MZ.det=0 := by simpa using det
  obtain ⟨z₀,hz₀,rep⟩ := representative
  obtain ⟨r₁,minor⟩ := native_minor_exists (d z₀ hz₀).D rep
  let pZ := CjZ f.fc r₁*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc r₁
  let cZ := PjZ f.fc r₁*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc r₁
  let bZ := PjZ f.fc r₁*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc r₁
  have map_p (z : K) (hz : z∈S) : pZ.map (evalRingHom z)=
      (d z hz).D.Cj r₁*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj r₁ := by
    simp only [pZ,Polynomial.map_add,Polynomial.map_mul,cmap z hz,bmap z hz]
  have pn : pZ≠0 := by
    intro z
    have e := map_p z₀ hz₀
    rw [z,Polynomial.map_zero] at e
    exact minor e.symm
  have pb (i : ℕ) : (pZ.coeff i).natDegree≤2*1902 := by
    unfold pZ
    rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have cb (i : ℕ) : (cZ.coeff i).natDegree≤2*1902 := by
    unfold cZ
    rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have bb (i : ℕ) : (bZ.coeff i).natDegree≤2*1902 := by
    unfold bZ
    rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
  have syz (j : Fin 3) : pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0 := by
    have sum := char2_det3_eq_sum MZ
    rw [detZ] at sum
    have h := char2_det3_cofactor_syzygy
      (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
      (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
      (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
    have pe (i : Fin 3) : (![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2] : Fin 3→_) i=PjZ f.fc i := by
      fin_cases i <;> rfl
    have ce (i : Fin 3) : (![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2] : Fin 3→_) i=CjZ f.fc i := by
      fin_cases i <;> rfl
    have be (i : Fin 3) : (![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2] : Fin 3→_) i=BjZ f.fc i := by
      fin_cases i <;> rfl
    simpa [pZ,cZ,bZ,pe,ce,be] using h j
  let Q := makeEscapeUZ pZ cZ bZ
  let E₀ := S.filter fun z => pZ.map (evalRingHom z)=0
  let E₁ := S.filter fun z => triEval Q z (P z)=0
  have ep : E₀.card≤2*1902 := card_evalZ_poly_eq_zero_le pZ pn pb S
  have qp : 1≤ q := by omega
  have esc := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q 1 (2*1902)
    (makeEscapeUZ_ne_zero pn) (makeEscapeUZ_natDegree_le pZ cZ bZ) (makeEscapeUZ_degZ_le pb cb bb)
    E₁ P Az (fun z hz => pd z (Finset.mem_filter.mp hz).1)
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => (d z (Finset.mem_filter.mp hz).1).fitSet ▸ (d z (Finset.mem_filter.mp hz).1).D.hAz_card)
    (fun z hz => agree z (Finset.mem_filter.mp hz).1)
    (fun z hz => bad z (Finset.mem_filter.mp hz).1)
  have fee : max ((2*1902:ℕ):ℚ) (arklibBoundPowQ q 1 (2*1902))≤((q*19999990000:ℕ):ℚ) := by
    rcases hq with rfl|rfl <;> decide +kernel
  have ec := (Nat.cast_le (α:=ℚ)).mp (esc.trans fee)
  refine ⟨E₀∪E₁,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro z hz out es
  obtain ⟨p,c,b,pne,_,s,zero⟩ := es
  have pzn : pZ.map (evalRingHom z)≠0 := fun h =>
    out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
  apply out
  apply Finset.mem_union_right E₀
  apply Finset.mem_filter.mpr
  refine ⟨hz,?_⟩
  change triEval (makeEscapeUZ pZ cZ bZ) z (P z)=0
  rw [triEval_makeEscapeUZ]
  have ms (j : Fin 3) : pZ.map (evalRingHom z)*(d z hz).D.Pj j+
      cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
  have ⟨cp,bp⟩ := syzygy_prop_of_minor_ne_zero (ms r₁) (ms 2) (s r₁) (s 2)
    (by rwa [map_p z hz] at pzn)
  have n : p.comp (X^2)≠0 := fun e => pne ((comp_X_sq_eq_zero_iff _).mp e)
  apply mul_left_cancel₀ n
  rw [mul_zero]
  have c2 : (pZ.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
      p.comp (X^2)*(cZ.map (evalRingHom z)).comp (X^2) := by
    rw [←mul_comp,←mul_comp,cp]
  have b2 : (pZ.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
      p.comp (X^2)*(bZ.map (evalRingHom z)).comp (X^2) := by
    rw [←mul_comp,←mul_comp,bp]
  have e : p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0 := by
    rw [←(d z hz).message]
    exact zero
  linear_combination (pZ.map (evalRingHom z)).comp (X^2)*e-b2-X*c2

/-- The actual fit set and low signed gap make the first-component test
automatic. The order-three count may include larger orders. -/
theorem fit_load_of_low_gap (D : KerD45Data) (upper : D.W_F<5872020)
    (gap : B6401FactorBound.G_val D.W_F D.k D.Az<62401) :
    2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i := by
  have g := B6401FactorBound.sum_2k_sub_1_le_G_val D.W_F D.k D.Az
  have h := D.hWF_lo
  have many := D.hAz_card
  change 1479061≤ D.Az.card at many
  rw [Finset.sum_sub_distrib,Finset.sum_const] at g
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at g
  have cast : ((∑ i∈D.Az,2*D.k i : ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ) := by
    push_cast
    rfl
  rw [←cast] at g
  norm_num [wY] at h g ⊢
  omega

theorem remove_escapes_of_low_gap {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902) (upper : f.WF<5872020)
    (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (d : ∀ z∈S,NativeAt f z (P z) (Az z))
    (detLoad : 3*f.WF-8*wY+1<2*(∑ i : I,KerD45Data.detOrd (f.k i)))
    (gap : ∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<62401)
    (pd : ∀ z∈S,(P z).natDegree≤ wY)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    ∃ E : Finset K,E.card≤20000000000*q ∧
      ∀ z (hz : z∈S),z∉E → ¬EscapeUZero (d z hz).D := by
  by_cases live : S.Nonempty
  · obtain ⟨z,hz⟩ := live
    refine remove_escapes hq f seed S P Az d detLoad ?_ pd agree bad
    refine ⟨z,hz,?_⟩
    apply fit_load_of_low_gap
    · rw [(d z hz).weight]
      exact upper
    · rw [(d z hz).weight,(d z hz).orders,(d z hz).fitSet]
      exact gap z hz
  · exact ⟨∅,by simp,fun z hz _ => (live ⟨z,hz⟩).elim⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativePlaneLabels6407

-- Source unit NativeNonescapeProtocol6407.lean
section UnitOfNativeNonescapeProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev escapeReserve (q : ℕ) := 20000000000*q


private theorem widen {u₀ u₁ : I→ K} {q : ℕ} {S E : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} {cap total : ℕ}
    (p : FamilyPayment u₀ u₁ q (S\E) P Az cap)
    (r : E.card+cap≤ total) : FamilyPayment u₀ u₁ q S P Az total := by
  classical
  obtain ⟨E',n,parts,cost,sub,cov,price,num⟩ := p
  refine ⟨E∪E',n,parts,cost,fun i => (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
  · intro z hz
    by_cases he : z∈E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  · have h := Finset.card_union_le E E'
    omega

private theorem small_payment {u₀ u₁ : I→ K} {q : ℕ} {S : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} {cap : ℕ} (h : S.card≤ cap) :
    FamilyPayment u₀ u₁ q S P Az cap := by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,
    fun i => Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativeNonescapeProtocol6407

-- Source unit H16TotalProfiles6407.lean
section UnitOfH16TotalProfiles6407
set_option Elab.async false

-- merged module MixedTotalProfiles6407
section Merged_MixedTotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def regular {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ ¬ exceptional f i

noncomputable def three {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=3

noncomputable def weight {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(2891*A+234*(regular f).card+1484*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  2891+(if i∈regular f then 234 else 0)+(if i∈three f then 1484 else 0)

noncomputable def missDepth {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 234 else 0

/-- The dimension inequality for the native mixed total-degree ticket. -/
def Surplus {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 54110776*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 646 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3125 646 234 8339 (T+646*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 645 q (T-H) 8334) <
    Fintype.card (TotalSlots wY (weight f) 646 q T 8339)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 645 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

end Merged_MixedTotalProfiles6407

-- merged module H16TotalProfiles6407
section Merged_H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open B6407MixedTotal (regular three)

noncomputable def weight {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(3000*A+80*(regular f).card+1050*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000+(if i∈regular f then 80 else 0)+(if i∈three f then 1050 else 0)

noncomputable def missDepth {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 80 else 0

/-- The dimension inequality for the native mixed total-degree ticket (P64 64.08). -/
def Surplus {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 900000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 520 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3080 520 80 8600 (T+520*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 519 q (T-H) 8595) <
    Fintype.card (TotalSlots wY (weight f) 520 q T 8600)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 519 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalProfiles6407
end UnitOfH16TotalProfiles6407

-- Source unit H16TotalNativeFailure6407.lean
section UnitOfH16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def exceptionalCount {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  count f.k 2-(regular f).card

noncomputable def nativeExceptional (D : KerD45Data) : ℕ :=
  (Finset.univ.filter fun i : I => D.k i=2 ∧
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card

theorem exceptional_eq_native {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    exceptionalCount f=nativeExceptional d.D := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i=2)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i)=regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  have e : (B.filter (exceptional f)).card=nativeExceptional d.D := by
    unfold nativeExceptional
    apply congrArg Finset.card
    ext i
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
  rw [s,e] at eq
  change B.card-(regular f).card=nativeExceptional d.D
  omega

end ProximityPrize.SubmissionBinaryLower.B6407H16Total
end UnitOfH16TotalNativeFailure6407

-- Source unit NativeCompanionRatios6432.lean
section UnitOfNativeCompanionRatios6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree

omit [CharP F 2] [PerfectRing F 2] in
theorem cap_add {u v : E} {m : ℤ}
    (a : u ≠ 0 → deg u ≤ m) (b : v ≠ 0 → deg v ≤ m) (n : u+v ≠ 0) :
    deg (u+v) ≤ m := by
  by_cases un : u = 0
  · rw [un,zero_add] at n ⊢
    exact b n
  by_cases vn : v = 0
  · rw [vn,add_zero] at n ⊢
    exact a n
  exact (spatialDegree_add_le n).trans (max_le (a un) (b vn))

omit [PerfectRing F 2] in
private theorem source_lower (g M m l : E) (k : ℕ)
    (split : M = l + (m^k)^4) :
    (g + m^k)^4 = (g^4 + M) + l := by
  rw [show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
  rw [add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem g_degree {g M m l : E} {s : ℤ} (s0 : 0 ≤ s)
    (small : deg l < 8) (split : M = l + m^8) (source : deg (g^4+M) ≤ s)
    (n : ∂ g ≠ 0) : 4 * deg (∂ g) ≤ s := by
  let v := g + m^2
  have v4 : v^4 = (g^4+M)+l := source_lower g M m l 2 (by rw [split,←pow_mul])
  have d : ∂ v = ∂ g := by unfold v; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have vn : v ≠ 0 := by
    intro h
    apply n
    rw [←d,h]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have le := spatialDegree_add_le (v4 ▸ pow_ne_zero 4 vn)
  rw [←v4,spatialDegree_pow vn] at le
  have c := rational_derivative_spatial_degree_le v (d ▸ n)
  rw [d] at c
  omega


/-- Differentiating the high fourth-power part of the locator leaves only the
low residual in R + ν T and the low derivative of ν. -/
theorem product_degree (R T ν : E) (n : ℤ) (tn : T ≠ 0)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0)
    (td : 4*deg T ≤ n)
    (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (nz : ∂ (R*T) ≠ 0) :
    2*deg (∂ (R*T)) ≤ n := by
  have form : ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2 := by
    have h : R*T = (R+ν*T)*T + ν*T^2 := by
      linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
    rw [h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
  rw [form] at nz ⊢
  suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2) ≤ n/2 by omega
  refine cap_add ?_ ?_ nz
  · intro dn
    have vn : R+ν*T ≠ 0 := by
      intro e
      apply dn
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [e,zero_mul]; simp⟩
    have hd := rational_derivative_spatial_degree_le _ dn
    rw [spatialDegree_mul vn tn] at hd
    have cap := rd.resolve_left vn
    omega
  · intro z
    have dn := left_ne_zero_of_mul z
    rw [spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
    have low := dν dn
    omega

/-- Differentiating the high fourth-power part of the locator leaves only the
low residual in R + ν T and the low derivative of ν. -/
theorem product_degree39 (R T ν : E) (n : ℤ) (tn : T ≠ 0)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0)
    (td : 4*deg T ≤ n)
    (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (nz : ∂ (R*T) ≠ 0) :
    2*deg (∂ (R*T)) ≤ n/2+2*deg T := by
  have form : ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2 := by
    have h : R*T = (R+ν*T)*T + ν*T^2 := by
      linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
    rw [h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
  rw [form] at nz ⊢
  suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2) ≤ (n/2+2*deg T)/2 by omega
  refine cap_add ?_ ?_ nz
  · intro dn
    have vn : R+ν*T ≠ 0 := by
      intro e
      apply dn
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [e,zero_mul]; simp⟩
    have hd := rational_derivative_spatial_degree_le _ dn
    rw [spatialDegree_mul vn tn] at hd
    have cap := rd.resolve_left vn
    omega
  · intro z
    have dn := left_ne_zero_of_mul z
    rw [spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
    have low := dν dn
    omega

/-- Remove the high Frobenius part of the locator before differentiating
one square root of the quotient. -/
theorem square_degree39 (R T ν U : E) (n : ℤ) (tn : T ≠ 0)
    (td : 4*deg T ≤ n) (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (low : ∃ h : E, deg (ν+h^4) < 4)
    (eq : R/T=U^2) (dn : ∂ U ≠ 0) :
    8*deg (T*∂ U) ≤ n+4*deg T := by
  obtain ⟨h,hh⟩ := low
  let V := U+h^2
  have d : ∂ V = ∂ U := by unfold V; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have vn : V≠0 := by
    intro z
    apply dn
    rw [←d,z]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have low : 2*deg V ≤ max 3 ((n-4*deg T)/4) := by
    have vv : V^2=(R+ν*T)/T+(ν+h^4) := by
      unfold V
      rw [add_pow_char _ _ 2,←pow_mul,add_div,eq,mul_div_cancel_right₀ _ tn]
      rw [add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
    have v2 := pow_ne_zero 2 vn
    have b : deg (V^2) ≤ max 3 ((n-4*deg T)/4) := by
      rw [vv] at v2 ⊢
      refine cap_add ?_ (fun _ => by omega) v2
      intro x
      have xn : R+ν*T ≠ 0 := fun z => x (by rw [z,zero_div])
      rw [spatialDegree_div xn tn]
      have lo := rd.resolve_left xn
      omega
    rw [spatialDegree_pow vn] at b
    exact b
  have d0 := rational_derivative_spatial_degree_le V (d ▸ dn)
  rw [d] at d0
  rw [spatialDegree_mul tn dn]
  omega

inductive Route where
  | product
  | quotient
  | even
  | fourth
  | root41
  | tilt41
  | logarithm

def Route.cap (t : Route) (n u rho : ℤ) : ℤ :=
  match t with
  | .product => n/2
  | .quotient => u
  | .even => n/4
  | .root41 => u+3
  | .tilt41 => n/4
  | .fourth => rho
  | _ => 0

def Route.point (t : Route) (G J W R T v : ℤ) : Prop :=
  match t with
  | .product => R+T-(R+T)%2 ≤ v
  | .quotient => (R+T)%2=0 ∧ G-G%2 ≤ v
  | .even => W%2=0 ∧ (R+T)%2=0 ∧ ∃ U : ℤ, 2*U=R-T ∧ T+U-U%2≤ v
  | .fourth => W%2=0 ∧ (R+T)%2=0 ∧ (R-T)%4=0 ∧ v=R ∧ G%4=0 ∧ (W-2*R)%4=0 ∧ (G+J-2*R)%4=0
  | .root41 => W%2=0 ∧ (R-T)%4=0 ∧ G%2=0 ∧ G-G%4 ≤ v
  | .tilt41 => W%2=0 ∧ (R-T)%4=0 ∧ G%4=0 ∧
      ∃ ξ ψ : ℤ, 2*ξ=W-2*R ∧ 2*ψ=G+J-2*R ∧
        T-ψ%2≤ v ∧ T+ξ-ξ%2-ψ≤ v
  | .logarithm => G%2=0 ∧ W-W%2-J-G ≤ v ∧ -(J%2) ≤ v

theorem flat_order {v : E} (vn : v ≠ 0) (d : ∂ v = 0) (x : F) :
    ord x v % 2 = 0 := by
  by_contra b
  exact (rational_derivative_odd_order x vn (by omega)).1 d

/-- The locator has a high fourth-power part. After peeling it from
the square root of the first quotient, the derivative pays only the low degree. -/
private theorem derivative_root41 {g ν V : E} {u : ℤ}
    (gu : g+ν≠0 → deg (g+ν)≤ u) (u0 : 0≤ u)
    (low : ∃ h : E, deg (ν+h^4)<4) (ve : g=V^2) (dv : ∂ V≠0) :
    deg ((∂ V)^2)≤ u+3 := by
  obtain ⟨h,hh⟩ := low
  let L := V+h^2
  have dl : ∂ L=∂ V := by unfold L; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have ln : L≠0 := by
    intro z; apply dv; rw [←dl,z]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have form : L^2=(g+ν)+(ν+h^4) := by
    unfold L
    rw [add_pow_char _ _ 2,←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have cap : deg (L^2)≤ u+3 := by
    have n := pow_ne_zero 2 ln
    rw [form] at n ⊢
    exact cap_add (fun z => by have := gu z; omega) (fun _ => by omega) n
  have bound := rational_derivative_spatial_degree_le L (dl ▸ dv)
  rw [dl] at bound
  rw [spatialDegree_pow ln] at cap
  rw [spatialDegree_pow dv]
  omega

private theorem fourth_split41 (R T ν g J r w : E) (n u : ℤ)
    (tn : T≠0) (gn : g≠0) (jn : J≠0) (wn : w≠0)
    (rn : R≠0) (r0 : r≠0) (ro : ∀ x : F,ord x r=ord x R)
    (eq : w = r^2+g*J) (low : ∃ h : E, deg (ν+h^4)<4)
    (gu : g+ν≠0 → deg (g+ν)≤ u) (u0 : 0≤ u)
    (td : 4*deg T≤ n) (dg : ∂ g=0) (dw : ∂ w=0)
    (flat : ∀ x : F, (ord x R-ord x T)%4=0) :
    ∃ (t : Route) (v : E), v ≠ 0 ∧ deg v ≤ t.cap (n/2+2*deg T) u (deg R) ∧
      ∀ x : F, t.point (ord x g) (ord x J) (ord x w) (ord x R) (ord x T) (ord x v) := by
  obtain ⟨V,ve⟩ := (rational_derivative_eq_zero_iff_square _).mp dg
  have vn : V≠0 := fun z => gn (by rw [ve,z,zero_pow (by decide)])
  have ov (x : F) : ord x g=2*ord x V := by rw [ve,ord_pow x vn]; rfl
  by_cases dv : ∂ V=0
  · have go (x : F) : ord x g%4=0 := by
      have h := flat_order vn dv x; rw [ov]; omega
    obtain ⟨ζ,ze⟩ := (rational_derivative_eq_zero_iff_square _).mp dw
    have zn : ζ≠0 := fun z => wn (by rw [ze,z,zero_pow (by decide)])
    let ξ := ζ/r
    let ψ := ξ+1
    have xn : ξ≠0 := div_ne_zero zn r0
    have y2 : ψ^2=g*J/r^2 := by
      unfold ψ ξ
      rw [add_pow_char _ _ 2,div_pow,←ze,one_pow,eq,add_div,div_self (pow_ne_zero _ r0)]
      linear_combination CharTwo.two_eq_zero (R:=E)
    have yn : ψ≠0 := fun z => div_ne_zero (mul_ne_zero gn jn) (pow_ne_zero 2 r0)
      (by rw [←y2,z,zero_pow (by decide)])
    have ox (x : F) : 2*ord x ξ=ord x w-2*ord x R := by
      unfold ξ
      rw [ord_div x zn r0,ro,ze,ord_pow x zn]
      change 2*_=2*ord x ζ-2*ord x R
      ring
    have oy (x : F) : 2*ord x ψ=ord x g+ord x J-2*ord x R := by
      have o := congrArg (ord x) y2
      rw [ord_pow x yn,ord_div x (mul_ne_zero gn jn) (pow_ne_zero _ r0),
        ord_mul x gn jn,ord_pow x r0,ro] at o
      exact o
    by_cases dx : ∂ ξ=0
    · refine ⟨.fourth,R,rn,le_rfl,?_⟩
      intro x
      have dy : ∂ ψ=0 := by
        have d : ∂ (1:E)=0 := (rational_derivative_eq_zero_iff_square _).mpr ⟨1,by simp⟩
        unfold ψ; rw [rationalDerivative_add,dx,d,add_zero]
      have yo := flat_order yn dy x
      have yl := oy x
      have xo := flat_order xn dx x
      have xl := ox x
      have rt := flat x
      refine ⟨flat_order wn dw x,by omega,rt,rfl,go x,by omega,by omega⟩
    · have dd : ∂ ψ=∂ ξ := by
        have d : ∂ (1:E)=0 := (rational_derivative_eq_zero_iff_square _).mpr ⟨1,by simp⟩
        unfold ψ; rw [rationalDerivative_add,d,add_zero]
      have dy : ∂ ψ≠0 := by rwa [dd]
      refine ⟨.tilt41,T*(∂ ψ/ψ),mul_ne_zero tn (div_ne_zero dy yn),?_,?_⟩
      · change _ ≤ (n/2+2*deg T)/4
        rw [spatialDegree_mul tn (div_ne_zero dy yn),spatialDegree_div dy yn]
        have := rational_derivative_spatial_degree_le _ dy
        omega
      intro x
      refine ⟨flat_order wn dw x,flat x,go x,ord x ξ,ord x ψ,ox x,oy x,?_⟩
      rw [ord_mul x tn (div_ne_zero dy yn),ord_div x dy yn]
      have l := rational_derivative_lower_order x yn dy
      have m := rational_derivative_lower_order x xn dx
      rw [dd] at l ⊢
      clear * - l m; omega
  · refine ⟨.root41,(∂ V)^2,pow_ne_zero _ dv,derivative_root41 gu u0 low ve dv,?_⟩
    intro x
    refine ⟨flat_order wn dw x,flat x,flat_order gn dg x,?_⟩
    rw [ord_pow x dv,ov]
    have o := rational_derivative_lower_order x vn dv
    change 2*ord x V-(2*ord x V)%4≤2*ord x (∂ V)
    clear * - o; omega

theorem geometry (R T ν g J r w : E) (n u : ℤ)
    (rn : R ≠ 0) (tn : T ≠ 0) (gn : g ≠ 0) (jn : J ≠ 0) (wn : w ≠ 0)
    (eq : w = r^2 + g*J)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0) (dg : ∂ g ≠ 0 → deg (∂ g) ≤ u)
    (td : 4*deg T ≤ n) (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (low : ∃ h : E, deg (ν+h^4) < 4)
    (gu : g+ν≠0 → deg (g+ν)≤ u) (u0 : 0≤ u)
    (r0 : r≠0) (ro : ∀ x : F,ord x r=ord x R) :
    ∃ (t : Route) (v : E), v ≠ 0 ∧ deg v ≤ t.cap (n/2+2*deg T) u (deg R) ∧
      ∀ x : F, t.point (ord x g) (ord x J) (ord x w) (ord x R) (ord x T) (ord x v) := by
  by_cases p : ∂ (R*T) = 0
  · have even (x : F) : (ord x R + ord x T)%2=0 := by
      rw [←ord_mul x rn tn]
      exact flat_order (mul_ne_zero rn tn) p x
    by_cases z : ∂ g = 0
    · by_cases dw : ∂ w = 0
      · obtain ⟨U,ue⟩ := ratio_square_of_flat_product R T tn p
        have eqU := ue.symm
        have un : U≠0 := fun z => div_ne_zero rn tn (by rw [eqU,z,zero_pow (by decide)])
        have eo (x : F) : ord x R-ord x T=2*ord x U := by
          rw [←ord_div x rn tn,eqU,ord_pow x un]
          rfl
        by_cases du : ∂ U=0
        · refine fourth_split41 R T ν g J r w n u tn gn jn wn rn r0 ro eq low gu u0 td z dw ?_
          intro x
          have uu := flat_order un du x
          have e := eo x
          clear * - uu e; omega
        · have hb := square_degree39 R T ν U n tn td rd low eqU du
          refine ⟨.even,T*∂ U,mul_ne_zero tn du,?_,?_⟩
          · change _ ≤ (n/2+2*deg T)/4
            omega
          · intro x
            refine ⟨flat_order wn dw x,even x,ord x U,(eo x).symm,?_⟩
            rw [ord_mul x tn du]
            have h := rational_derivative_lower_order x un du
            clear * - h
            omega
      have d : ∂ w = g * ∂ J := by
        rw [eq,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul,
          z,zero_mul,zero_add]
      have dj : ∂ J ≠ 0 := fun h => dw (by rw [d,h,mul_zero])
      refine ⟨.logarithm,∂ J/J,div_ne_zero dj jn,?_,?_⟩
      · rw [spatialDegree_div dj jn]
        change _ ≤ (0:ℤ)
        have e := rational_derivative_spatial_degree_le _ dj
        omega
      · intro x
        have kw := rational_derivative_lower_order x wn dw
        rw [d,ord_mul x gn dj] at kw
        have kj := rational_derivative_lower_order x jn dj
        rw [ord_div x dj jn]
        exact ⟨flat_order gn z x,by omega,by omega⟩
    · exact ⟨.quotient,∂ g,z,dg z,fun x => ⟨even x,rational_derivative_lower_order x gn z⟩⟩
  · have cap := product_degree39 R T ν n tn dν td rd p
    refine ⟨.product,∂ (R*T),p,by change _ ≤ (n/2+2*deg T)/2; omega,?_⟩
    intro x
    have h := rational_derivative_lower_order x (mul_ne_zero rn tn) p
    rw [ord_mul x rn tn] at h
    exact h

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionRatios6432

-- Source unit NativePlaceBetaZeroLevel6407.lean
section UnitOfNativePlaceBetaZeroLevel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407ExteriorHasse
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

variable {F : Type*} [Field F] [CharP F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

theorem beta_quotient_flat_iff_polynomial {d e : F[X]} (en : e≠0) [PerfectRing F 2] :
    rationalDerivative (ι d/ι e)=0 ↔ (d*e).derivative=0 := by
  have m (p : F[X]) (pn : p≠0) : ι p≠0 := fun z => pn
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  rw [rationalDerivative_fraction _ _ (m _ en)]
  constructor
  · intro h
    by_contra! z
    exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ en)) h
  · intro z
    rw [z,map_zero,zero_div]

/-- A reduced quotient has a flat derivative exactly when both of its raw
polynomials have zero derivative. -/
theorem derivative_mul_zero_iff_coprime {d e : F[X]} (cop : IsCoprime d e) :
    (d*e).derivative=0 ↔ d.derivative=0 ∧ e.derivative=0 := by
  constructor
  · intro h
    have side (f g : F[X]) (c : IsCoprime f g) (z : (f*g).derivative=0) : f.derivative=0 := by
      rw [derivative_mul] at z
      have dv : f ∣ f.derivative*g := by
        refine ⟨-g.derivative,?_⟩
        linear_combination z
      have d := c.dvd_of_dvd_mul_right dv
      by_cases fd : f.natDegree=0
      · exact derivative_of_natDegree_zero fd
      · by_contra! non
        exact (not_le_of_gt (natDegree_derivative_lt fd)) (natDegree_le_of_dvd d non)
    exact ⟨side _ _ cop h,side _ _ cop.symm (by rwa [mul_comm])⟩
  · rintro ⟨hd,he⟩
    simp [derivative_mul,hd,he]

/-- At level zero the polynomial `(d e)'` accounts for all multiplicities
beyond the first among the distinct numerator roots. -/
theorem beta_level_zero_excess_root_budget [IsAlgClosed F] (d e : F[X])
    (dn : d≠0) (en : e≠0) (diff : (d*e).derivative≠0) :
    d.natDegree ≤ d.roots.toFinset.card + (d*e).derivative.natDegree := by
  let roots := d.roots.toFinset
  have localOrder (x : F) (_ : x∈roots) : d.rootMultiplicity x≤(d*e).derivative.rootMultiplicity x+1 := by
    have lo := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x diff
    rw [rootMultiplicity_mul (mul_ne_zero dn en)] at lo
    omega
  have s := Finset.sum_le_sum (s := roots) localOrder
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
    sum_multiplicities_eq_degree d roots Finset.Subset.rfl] at s
  have b := sum_multiplicities_le_degree (d*e).derivative roots
  change d.natDegree≤ roots.card+_
  omega

/-- Removing the locator's large Frobenius power bounds the derivative
of the reduced ratio at the corresponding beta level. -/
theorem beta_level_derivative_cap (j : ℕ) (M low high d e Mn : F[X])
    (small : 0< low.natDegree ∧ low.natDegree<2^j) (en : e≠0)
    (linear : high.derivative.natDegree≤0) (split : M=low+high^(2^j))
    (source : Mn=M*e^(2^j)+d^(2^j)) :
    (d*e).derivative.natDegree≤ e.natDegree+Mn.natDegree/(2^j) := by
  let P := d+high*e
  have pos : 0<(2:ℕ)^j := by positivity
  have lo : low≠0 := fun z => (Nat.ne_of_gt small.1) (by rw [z,natDegree_zero])
  have lowDegree : (low*e^(2^j)).natDegree=low.natDegree+2^j*e.natDegree := by
    rw [natDegree_mul lo (pow_ne_zero _ en),natDegree_pow]
  have re : Mn=low*e^(2^j)+P^(2^j) := by
    rw [source,split]
    unfold P
    rw [add_pow_char_pow _ _ 2 j,mul_pow]
    ring
  have pd : 2^j*P.natDegree≤ Mn.natDegree ∧ 2^j*e.natDegree≤ Mn.natDegree := by
    have pd := natDegree_pow P (2^j)
    have ne : (low*e^(2^j)).natDegree≠(P^(2^j)).natDegree := by
      intro eq
      have rem := congrArg (fun n : ℕ => n%(2^j)) eq
      rw [lowDegree,pd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at rem
      exact (Nat.ne_of_gt small.1) rem
    rw [re,← pd]
    by_cases order : (P^(2^j)).natDegree<(low*e^(2^j)).natDegree
    · rw [natDegree_add_eq_left_of_natDegree_lt order]
      omega
    · have lt : (low*e^(2^j)).natDegree<(P^(2^j)).natDegree := by omega
      rw [natDegree_add_eq_right_of_natDegree_lt lt]
      omega
  have pCap : P.natDegree≤ Mn.natDegree/(2^j) := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.1)
  have eCap : e.natDegree≤ Mn.natDegree/(2^j) := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.2)
  have eq : (d*e).derivative=high.derivative*e^2+(P*e).derivative := by
    have exp : P*e=d*e+high*e^2 := by unfold P; ring
    rw [exp,derivative_add,derivative_mul (f:=high),derivative_square,mul_zero,add_zero]
    linear_combination -CharTwo.two_eq_zero (R := F[X])*high.derivative*e^2
  have h : (high.derivative*e^2).natDegree≤2*e.natDegree := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have t : (P*e).derivative.natDegree≤ P.natDegree+e.natDegree :=
    (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have sum := natDegree_add_le (high.derivative*e^2) (P*e).derivative
  rw [←eq] at sum
  omega

theorem beta_level_zero_derivative_cap (M low high d e Mn : F[X])
    (small : 0< low.natDegree ∧ low.natDegree<8) (en : e≠0)
    (linear : high.derivative.natDegree≤0) (split : M=low+high^8)
    (source : Mn=M*e^8+d^8) :
    (d*e).derivative.natDegree≤ e.natDegree+Mn.natDegree/8 :=
  beta_level_derivative_cap 3 M low high d e Mn small en linear split source

section Native

open B6407Table4Common B6407ExteriorNative B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field

/-- Split the actual additive locator at exponent eight. The low summand
contains its nonzero linear term, and the high root is still linearized. -/
theorem linearized_power_split [PerfectRing F 2] (j : ℕ) (jp : 0< j) (M : F[X])
    (linearized : ∀ n : ℕ, M.coeff n≠0 → ∃ j : ℕ, n=2^j) (lc : M.coeff 1≠0) :
    ∃ low high : F[X], 0< low.natDegree ∧ low.natDegree<2^j ∧ high.derivative.natDegree≤0 ∧
      M=low+high^(2^j) := by
  have jp' : 0 < (2:ℕ)^j := by positivity
  have jt : 1 < (2:ℕ)^j := Nat.one_lt_pow (Nat.ne_of_gt jp) (by decide)
  let small := M.support.filter (fun n => n<2^j)
  let large := M.support.filter (fun n => 2^j≤ n)
  let co (n : ℕ) := ((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
  let low := ∑ n∈small, monomial n (M.coeff n)
  let high := ∑ n∈large, monomial (n/(2^j)) (co n)
  have power (n : ℕ) (hn : n∈large) : ∃ k : ℕ, n=2^j*2^k := by
    change n∈M.support.filter (fun n => 2^j≤ n) at hn
    obtain ⟨hn,ge⟩ := Finset.mem_filter.mp hn
    obtain ⟨k,nform⟩ := linearized n (mem_support_iff.mp hn)
    have kge : j≤ k := by
      by_contra! small
      rw [nform] at ge
      exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) small)) ge
    exact ⟨k-j,by rw [nform,← pow_add,show j+(k-j)=k by omega]⟩
  have lowCap : low.natDegree≤2^j-1 := by
    unfold low
    apply natDegree_sum_le_of_forall_le
    intro n hn
    change n∈M.support.filter (fun n => n<2^j) at hn
    have lt := (Finset.mem_filter.mp hn).2
    exact (natDegree_monomial_le _).trans (by omega)
  have hasLow : 1∈small := by
    change 1∈M.support.filter (fun n => n<2^j)
    exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc, jt⟩
  have oneCoeff : low.coeff 1=M.coeff 1 := by
    unfold low
    rw [finsetSum_coeff,Finset.sum_eq_single 1]
    · rw [coeff_monomial,Finsupp.single_eq_same]
    · intro n _ hn
      rw [coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
    · exact fun h => (h hasLow).elim
  have lowPos : 0< low.natDegree := by
    by_contra! ld
    have e := natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
    exact lc (oneCoeff.symm.trans e)
  have highDer : high.derivative.natDegree≤0 := by
    unfold high
    rw [map_sum]
    apply natDegree_sum_le_of_forall_le
    intro n hn
    obtain ⟨k,rfl⟩ := power n hn
    rw [Nat.mul_div_cancel_left _ jp',derivative_monomial]
    by_cases h : k=0
    · subst k
      exact natDegree_monomial_le _
    · have even : 2∣2^k := by
        simpa only [pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
      have z : ((2^k:ℕ):F)=0 := (CharP.cast_eq_zero_iff F 2 _).mpr even
      simp [z]
  have hPow : high^(2^j)=∑ n∈large,monomial n (M.coeff n) := by
    unfold high
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨k,hk⟩ := power n hn
    have coeffPow : (co n)^2^j=M.coeff n :=
      iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
    have ex : n/(2^j)*2^j=n := by
      rw [hk,Nat.mul_div_cancel_left _ jp']
      ring
    rw [monomial_pow,ex,coeffPow]
  have apart : Disjoint small large := Finset.disjoint_left.mpr (fun n a b => by
    change n∈M.support.filter (fun n => n<2^j) at a
    change n∈M.support.filter (fun n => 2^j≤ n) at b
    have lo := (Finset.mem_filter.mp a).2
    have hi := (Finset.mem_filter.mp b).2
    omega)
  have coverage : small∪large=M.support := by
    ext n
    simp only [small,large,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      by_cases lo : n<2^j
      · exact Or.inl ⟨h,lo⟩
      · exact Or.inr ⟨h,by omega⟩
  refine ⟨low,high,lowPos,by omega,highDer,?_⟩
  rw [hPow]
  unfold low
  rw [← Finset.sum_union apart,coverage]
  exact M.sum_monomial_eq.symm

theorem native_locator_eighth_split : ∃ low high : K[X],
    0< low.natDegree ∧ low.natDegree<8 ∧ high.derivative.natDegree≤0 ∧ Ndom=low+high^8 := by
  obtain ⟨linearized,lc⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at linearized lc
  exact linearized_power_split 3 (by decide) Ndom linearized lc

theorem native_locator_power_split (j : ℕ) (jp : 0< j) : ∃ low high : K[X],
    0< low.natDegree ∧ low.natDegree<2^j ∧ high.derivative.natDegree≤0 ∧ Ndom=low+high^(2^j) := by
  obtain ⟨linearized,lc⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at linearized lc
  exact linearized_power_split j jp Ndom linearized lc

theorem native_beta_level_zero_derivative_cap (d e Mn : K[X]) (en : e≠0)
    (source : Mn=Ndom*e^8+d^8) :
    (d*e).derivative.natDegree≤ e.natDegree+Mn.natDegree/8 := by
  obtain ⟨low,high,lo,hi,hd,m⟩ := native_locator_eighth_split
  exact beta_level_zero_derivative_cap Ndom low high d e Mn ⟨lo,hi⟩ en hd m source



end Native


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaZeroLevel6407

-- Source unit NativeCompanionNormalized6432.lean
section UnitOfNativeCompanionNormalized6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))


theorem ext_deriv {v : E} {m : ℤ} (h : ∂ v ≠ 0 → deg (∂ v) ≤ m)
    (n : ∂ (ext v) ≠ 0) : deg (∂ (ext v)) ≤ m := by
  rw [rationalDerivative_extend] at n ⊢
  have dn := (_root_.map_ne_zero ext).mp n
  rw [spatialDegree_extend jK _ dn]
  exact h dn

private theorem muldeg (u v : K[X]) : (u*v).natDegree ≤ u.natDegree+v.natDegree := natDegree_mul_le
private theorem adddeg (u v : K[X]) : (u+v).natDegree ≤ max u.natDegree v.natDegree := natDegree_add_le _ _

theorem nu_low {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (n : ∂ (planeMap A.nu) ≠ 0) : deg (∂ (planeMap A.nu)) ≤ 0 := by
  obtain ⟨l,m,_,low,_,split⟩ := native_locator_eighth_split
  let P := (C A.gamma)^4 * ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have sd : P.natDegree ≤ 2 := by
    have r := muldeg (C A.gamma ^ 4)
      ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have h := adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have e := muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
    simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
    exact r.trans (h.trans (max_le (by decide) e))
  have form : (planeMap A.nu)^4 + planeMap Ndom = planeMap P := by
    have q : A.nu^4 + Ndom = P := by
      have h : Ndom = A.nu^4 + P := A.loc
      rw [h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [←map_pow,←map_add,q]
  have spl : planeMap Ndom=planeMap l + (planeMap m)^8 := by rw [split,map_add,map_pow]
  have lo : deg (planeMap l) < 8 := by rw [spatialDegree_algebraMap]; omega
  have hi : deg ((planeMap A.nu)^4 + planeMap Ndom) ≤ 2 := by
    rw [form,spatialDegree_algebraMap]
    exact_mod_cast sd
  have c := g_degree (by decide : (0:ℤ)≤2) lo spl hi n
  omega

theorem nu_split39 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    : ∃ h : G, deg (ext (planeMap A.nu)+h^4) < 4 := by
  obtain ⟨l,m,_,bound,_,split⟩ := native_locator_power_split 4 (by decide)
  change l.natDegree<16 at bound
  change Ndom=l+m^16 at split
  let P := (C A.gamma)^4 * ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have sd : P.natDegree ≤ 2 := by
    have r := muldeg (C A.gamma ^ 4)
      ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have h := adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have e := muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
    simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
    exact r.trans (h.trans (max_le (by decide) e))
  have form : (A.nu+m^4)^4=l+P := by
    have h : Ndom=A.nu^4+P := A.loc
    rw [show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
    rw [split] at h
    linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
  have sm : (A.nu+m^4).natDegree < 4 := by
    have dc := natDegree_add_le l P
    rw [← form,natDegree_pow] at dc
    omega
  refine ⟨ext (planeMap m),?_⟩
  rw [←map_pow,←map_add,←map_pow,←map_add]
  by_cases z : A.nu+m^4=0
  · rw [z,map_zero,map_zero]
    simp [spatialDegree]
  rw [spatialDegree_extend jK _ (nz _ z),spatialDegree_algebraMap]
  exact_mod_cast sm

private theorem g_low {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Pzero : A.P=0)
    (n : ∂ (planeMap A.G / planeMap A.layer.den) ≠ 0) :
    deg (∂ (planeMap A.G / planeMap A.layer.den)) ≤
      (max B.num.natDegree B.den.natDegree:ℤ) - A.layer.den.natDegree := by
  obtain ⟨c,cn,dd,nn,_,_,_⟩ := A.cross_zero_proportional B Pzero
  have mult (p : K[X]) : (C c*p).natDegree=p.natDegree := by
    by_cases h : p = 0
    · rw [h,mul_zero]
    rw [natDegree_mul (C_ne_zero.mpr cn) h,natDegree_C,zero_add]
  rw [nn,dd,mult,mult]
  have dn := nz _ A.layer.den_ne
  have form : planeMap A.G / planeMap A.layer.den =
      planeMap A.nu + planeMap (C A.gamma*A.layer.num) / planeMap A.layer.den := by
    simp only [NativeAlphaData.G,alphaG,map_add,map_mul]
    field_simp
  rw [form,rationalDerivative_add] at n ⊢
  refine cap_add ?_ ?_ n
  · intro h
    have l := nu_low A h
    omega
  · intro h
    have nl : planeMap (C A.gamma*A.layer.num) ≠ 0 := by
      intro z
      apply h
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [z,zero_div]; simp⟩
    have d := rational_derivative_spatial_degree_le _ h
    rw [spatialDegree_div nl dn,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
    have m := muldeg (C A.gamma) A.layer.num
    rw [natDegree_C,zero_add] at m
    omega

theorem normalized
    {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Pzero : A.P=0) :
    ∃ (t : Route) (v : G), v≠0 ∧
      deg v ≤ t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
        ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) ∧
      ∀ x : L,
        let o := ord x (ext A.layer.next)
        let l := -ord x (ext (nativeShiftedQuotient s q r))
        let a := ord x (ext (planeMap (D.gj 2)))
        let g := ord x (ext (planeMap A.G))
        let z := ord x (ext (planeMap B.den))
        let H := ord x (ext (nativeDeterminantValue p q r))
        ∃ J W : ℤ, 2*J=o-l+2*z-2*a ∧ 2*W=H-2*a ∧
          t.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v) := by
  let a := planeMap (D.gj 2)
  let f := A.layer.next
  let d := planeMap A.layer.den
  let e := planeMap A.G
  let c := planeMap (C A.gamma)
  let g := e/d
  let J := f*A.phi*d/a
  let w := (c*R)^2 + g*J
  have an : a≠0 := nz _ D.g2_ne_zero
  have fn : f≠0 := A.layer.next_ne
  have dn : d≠0 := nz _ A.layer.den_ne
  have qe : planeMap q=f*e^2 := A.layer.wronskian
  have en : e≠0 := fun z => nz _ qn (by rw [qe,z,zero_pow (by decide),mul_zero])
  have pn := A.phi_ne r p0 p2 q2 r2 norm
  have gn : g≠0 := div_ne_zero en dn
  have jn : J≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
  have rel := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have he : planeMap (C (Ndom.coeff 1)) = c^4 := by
    unfold c
    rw [←A.gamma_eq,map_pow,map_pow]
  have ue : nativeShiftedQuotient s q r=f*A.phi^2 := A.shifted_eq r p2 q2 r2 norm
  rw [qe,ue,he] at rel
  have we : nativeDeterminantValue p q r = w^2*a^2 := by
    have term : g*J = f*A.phi*e/a := by unfold g J; field_simp
    unfold w
    rw [term,add_pow_char _ _ 2,div_pow]
    field_simp
    linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
  have wn : w≠0 := fun z => native_determinant_nonzero s p q r p2 q2 r2
    (by rw [we,z,zero_pow (by decide),zero_mul])
  have ne (v : E) (n : v≠0) : ext v ≠ 0 := (_root_.map_ne_zero ext).mpr n
  obtain ⟨td,rd⟩ := A.quartic_infinity Tn norm
  have tl : 4*deg (ext T) ≤ NativeAlphaData.bound4 D s-2097152 := by
    rwa [spatialDegree_extend jK _ Tn]
  have rl : ext R+ext (planeMap A.nu)*ext T=0 ∨
      4*deg (ext R+ext (planeMap A.nu)*ext T) ≤ NativeAlphaData.bound4 D s-2097152 := by
    rw [←map_mul,←map_add]
    by_cases zero : R+planeMap A.nu*T=0
    · left; rw [zero,map_zero]
    right
    rw [spatialDegree_extend jK _ zero]
    exact rd.resolve_left zero
  have eq : ext w = (ext (c*R))^2 + ext g*ext J := by unfold w; simp only [map_add,map_pow,map_mul]
  have cn : c≠0 := nz _ (C_ne_zero.mpr A.gamma_ne)
  obtain ⟨u0,cn0,dd,nn,_,_,_⟩ := A.cross_zero_proportional B Pzero
  have mult (p : K[X]) : (C u0*p).natDegree=p.natDegree := by
    by_cases h : p = 0
    · rw [h,mul_zero]
    rw [natDegree_mul (C_ne_zero.mpr cn0) h,natDegree_C,zero_add]
  have gu : ext g+ext (planeMap A.nu)≠0 →
      deg (ext g+ext (planeMap A.nu))≤
        (max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree := by
    rw [←map_add,nn,dd,mult,mult]
    have form : g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den := by
      unfold g e d
      simp only [NativeAlphaData.G,alphaG,map_add,map_mul]
      field_simp [show planeMap A.layer.den≠0 from dn]
      linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
    rw [form]
    intro n
    have vn := (_root_.map_ne_zero ext).mp n
    have nl : planeMap (C A.gamma*A.layer.num) ≠ 0 :=
      fun z => vn (by rw [z,zero_div])
    rw [spatialDegree_extend jK _ vn,spatialDegree_div nl dn,
        spatialDegree_algebraMap,spatialDegree_algebraMap]
    have m := muldeg (C A.gamma) A.layer.num
    rw [natDegree_C,zero_add] at m
    omega
  have rord (x : L) : ord x (ext (c*R))=ord x (ext R) := by
    rw [map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
    unfold c
    rw [extended_constant_order,zero_add]
  obtain ⟨t,v,vn,cap,pt⟩ := geometry (ext R) (ext T) (ext (planeMap A.nu)) (ext g)
    (ext J) (ext (c*R)) (ext w) _ _ (ne _ Rn) (ne _ Tn) (ne _ gn) (ne _ jn) (ne _ wn)
    eq (ext_deriv (nu_low A)) (ext_deriv (g_low A B Pzero)) tl rl (nu_split39 A) gu
      (by rw [dd,mult]; omega) (ne _ (mul_ne_zero cn Rn)) rord
  rw [spatialDegree_extend jK _ Tn,spatialDegree_extend jK _ Rn] at cap
  refine ⟨t,v,vn,cap,?_⟩
  intro x
  obtain ⟨u,un,hd,_⟩ := A.cross_zero_proportional B Pzero
  have z : ord x (ext (planeMap B.den))=ord x (ext d) := by
    rw [hd,map_mul,map_mul,ord_mul x (ne _ (nz _ (C_ne_zero.mpr un))) (ne _ dn),
      extended_constant_order,zero_add]
  have uo := congrArg (fun a => ord x (ext a)) ue
  have wo := congrArg (fun a => ord x (ext a)) we
  simp only [map_mul,map_pow] at uo wo
  rw [ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw [ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ wn),
    ord_pow x (ne _ an)] at wo
  have ge : ord x (ext g)=ord x (ext e)-ord x (ext d) := by
    unfold g
    rw [map_div₀,ord_div x (ne _ en) (ne _ dn)]
  have je : ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a) := by
    unfold J
    simp only [map_mul,map_div₀]
    rw [ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn)) (ne _ an),
      ord_mul x (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn),ord_mul x (ne _ fn) (ne _ pn)]
  refine ⟨ord x (ext J),ord x (ext w),?_,?_,?_⟩
  · change 2*ord x (ext J)=ord x (ext f)- -ord x (ext (nativeShiftedQuotient s q r))+
      2*ord x (ext (planeMap B.den))-2*ord x (ext a)
    omega
  · change 2*ord x (ext w)=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)
    omega
  · have site := pt x
    rw [ge,←z] at site
    exact site

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionNormalized6432

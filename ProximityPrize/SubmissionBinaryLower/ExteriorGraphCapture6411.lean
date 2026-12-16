import ProximityPrize.SubmissionBinaryLower.ExteriorClean6411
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

theorem graph_external6411 (F G : ContactPoly (Polynomial K)) (rho : K[X]) (z : K)
    (P : K[X]) (s n : ℕ) (hf : F.natDegree≤1) (hg : G.natDegree≤s)
    (onF : evalContact (evalZContact F z) P=0)
    (un : IsCoprime rho (((evalZContact F z).coeff 1).eval P))
    (div : spatialEmbed6411 (rho^n)∣resultant F G 1 s) :
    rho^n∣evalContact (evalZContact G z) P := by
  obtain ⟨v,hv⟩ := div
  let φ := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  have h := congrArg (fun Q => (φ Q).eval P) hv
  have hspec : (φ (resultant F G 1 s)).eval P =
      ((evalZContact F z).coeff 1).eval P ^ s * evalContact (evalZContact G z) P := by
    rw [←Polynomial.resultant_map_map F G 1 s φ]
    exact B6402MissedFibres.resultant_on_witness (evalZContact F z) (evalZContact G z) P s
      (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) onF
  change (φ (resultant F G 1 s)).eval P = (φ (spatialEmbed6411 (rho^n)*v)).eval P at h
  rw [hspec,map_mul,eval_mul] at h
  change _ = BCHKSSubstitutionVanish.triEval (spatialEmbed6411 (rho^n)) z P * _ at h
  rw [spatialEmbed_specialize6411] at h
  exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩

theorem capture_from_ordered_exterior6411 {w W WF s q T H J : ℕ}
    (hw : 1<w) (hs : 1≤s)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (k m b : I→ℕ) (br regularPrimary : R→ℕ) (be er : E→ℕ)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (testOrder : ∀ r,2*regularPrimary r+3*s≤resultantOrder (m (reg r)) (k (reg r)) s)
    (regForm : ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))))
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (extra : ℕ)
    (qext : spatialEmbed6411 (rho^extra) ∣ resultant F (source q T u) 1 s)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l<br r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ excluded : Finset K,excluded.card≤Fintype.card R*H ∧
      (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤T+s*H) ∧
      (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
      ∀ z∉excluded,∀ P : K[X],P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
        triEval (resultant F (source q T u) 1 s) z P=0 := by
  classical
  let G := source q T u
  let Q := resultant F G 1 s
  have hw0 : 0<w := by omega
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
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
    omega
  refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
  intro z hz P pd onF units load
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
  have extPow := graph_external6411 F G rho z P s extra slope.le Gs onF units qext
  letI := Classical.decEq I
  have vanish := zero_of_orders_exterior6411 x rho _ pn away extra n pow extPow (dG.trans_lt load)
  exact triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish

theorem capture_from_exterior6411 {w W WF s q T H J : ℕ}
    (hw : 1<w) (hs : 1≤s)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (extra : ℕ)
    (qext : spatialEmbed6411 (rho^extra) ∣ resultant F (source q T u) 1 s)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s≤2*l+j → j≤J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ excluded : Finset K,excluded.card≤Fintype.card R*H ∧
      (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤T+s*H) ∧
      (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
      ∀ z∉excluded,∀ P : K[X],P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
        triEval (resultant F (source q T u) 1 s) z P=0 := by
  have hw0 : 0<w := by omega
  have testOrder (r : R) : 2*m (reg r)+3*s≤resultantOrder (m (reg r)) (k (reg r)) s := by
    rw [kreg r]
    simp only [resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
  have regForm (r : R) : ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))) := by
    have h := ord (reg r)
    rw [kreg r] at h
    simpa only [B6402RegularWitness.top F _ _ quartic.le] using
      B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
  exact capture_from_ordered_exterior6411 hw hs x y reg ex k m b br (fun r => m (reg r)) be er mark
    fc F heq height irr slope inv quartic ord testOrder regForm regF
    u v rho pn away extra qext proper qcap primary regTests L exForm exTests

#print axioms capture_from_exterior6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

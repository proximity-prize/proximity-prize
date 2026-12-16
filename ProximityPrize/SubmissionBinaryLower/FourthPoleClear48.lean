import ProximityPrize.SubmissionBinaryLower.FourthPoleFinish48
namespace ProximityPrize.SubmissionBinaryLower.Pole48

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407MixedGradedShear P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type} [Fintype I] [DecidableEq I] [Fintype R]



theorem cleared48 {w W WF s q T H J d d1 : ℕ} {bonus:K→ℕ}
    (hw : 1< w) (hs : 1≤ s)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      ∃ r : R,reg r=i ∧ br r=b i)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤ WF) (hwf : w-1≤ WF)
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

    (U:Finset I) (S:Finset K) (P₀:K→ K[X]) (t:K[X])
    (p:FixedData F x y k U S P₀ t H)
    (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) →
       FixedPrize F (source q T u) x y k U S P₀ t s d d1 ∧ Moved x S P₀ t bonus F (source q T u)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
      (∀ i,(k i=0 → Tangent47.fibre F (x i) (y i) 1 ≠ 0) → bill (k i) (m i) s d d1 (i∈U)≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded, z∈S → ∀ (fits : Finset I),(P₀ z).natDegree≤ w → evalContact (evalZContact F z) (P₀ z)=0 →
        (∀ i,i∈fits ↔ (P₀ z).eval (x i)=(y i).eval z) →
        (∀i,k i=0 → i∈fits → (Tangent47.fibre F (x i) (y i) 1).eval z ≠ 0) →
        W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
        BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0 := by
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
  obtain ⟨fp,mv⟩:=law ordR
  have regOrd (r : R) : OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s) := by
    simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
      show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
  have loc (i : I) (hi : i∈regularSites) :
      C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q := by
    obtain ⟨r,hr,hb⟩ := cover i hi
    rw [←hr,←hb]
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have locAll (r : R) : C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q := by
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have regForm (r : R) : ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))) := by
    have h := ord (reg r)
    rw [kreg r] at h
    simpa only [B6402RegularWitness.top F _ _ quartic.le] using
      B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
  obtain ⟨excluded,count,safe⟩ := B6402RegularExceptions.excluded F q H height
    (fun r : R => x (reg r)) Finset.univ
    (fun r _ => B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
    omega

  have loss : excluded.card ≤ Fintype.card R*H := by simpa only [Finset.card_univ] using count
  obtain ⟨Q',qn,eq⟩ := factored x regularSites depth Q proper loc
  have ln := loc_ne x regularSites depth
  have qp : Q'.natDegree≤ J+4*s := by
    change Q.natDegree≤ J+4*s at qcap
    rw [eq,natDegree_mul ln qn] at qcap
    omega
  have weight : weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) := by
    have h : weightedSupportDegree Q w≤ W+s*(WF-(w-1)) := by
      simpa only [one_mul] using
        weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
    rw [eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
    exact h
  refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩

  · intro i fhn
    have hr := residual_line x regularSites depth i (y i) Q Q' qn eq
    have ho : bill (k i) (m i) s d d1 (i∈U) ≤ lineOrd Q (x i) (y i) := by
      apply (ordGE_iff proper _ _ _).mp

      exact p.line s d d1 G fp i (m i) fhn (ordR i)
    omega
  · intro z hz zS fits pd onF agree unitfit load
    let P:=P₀ z
    let n (i : I) := if i∈fits then 2*m i else 2*b i
    have div (i:I) : (X-C (x i))^(n i)∣evalContact (evalZContact G z) P := by
      by_cases h : i∈fits
      · rw [show n i=2*m i by simp only [n,ite_eq_left h]]
        exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
          (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) ((agree i).mp h)
      simp only [n,ite_eq_right h]
      by_cases b0:b i=0
      · simp [b0]
      obtain ⟨r,hr,dR⟩:=mark i b0
      have hh : ¬P.eval (x i)=(y i).eval z := fun eq => h ((agree i).mpr eq)
      have dep : br r=b (reg r) := dR.trans (congrArg b hr).symm
      rw [←hr,←dep]
      exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
        slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
    have dG := natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
      (B6402WitnessRootLoad.specialize_degree w W G Gw z)

    have miss (i:I) (hk:k i=0) : b i=0 := by
      by_contra hb
      obtain ⟨r,hr,_⟩:=mark i hb
      have h:=kreg r
      rw [hr,hk] at h
      contradiction
    have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
    have root : BCHKSSubstitutionVanish.triEval Q z P=0 :=
      triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
    rw [eq,P64Cofactor.triEval_mul] at root
    exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)

end ProximityPrize.SubmissionBinaryLower.Pole48

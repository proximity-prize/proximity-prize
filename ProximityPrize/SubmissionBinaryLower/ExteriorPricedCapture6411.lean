import ProximityPrize.SubmissionBinaryLower.ExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.ExteriorInterpolation6411
import ProximityPrize.SubmissionBinaryLower.ExteriorRemainder6411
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

open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R]


theorem cleared_from_exterior6411 {w W WF s q T H J : ℕ}
    (hw : 1<w) (hs : 1≤s)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (extra old : ℕ)
    (wide : W=old+extra*rho.natDegree) (extDiv : spatialEmbed6411 (rho^extra) ∣ resultant F (source q T u) 1 s)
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
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤J+4*s ∧
      excluded.card≤Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤old+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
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
  obtain ⟨excluded,loss,zcap,_,captures⟩ := capture_from_exterior6411 hw hs x y reg ex k m b br be er
    mark fc F heq height irr slope inv quartic ord kreg regF u v rho pn away extra extDiv proper qcap primary regTests L exForm exTests
  have oldLoc : locator x regularSites depth ∣ Q := by
    obtain ⟨u,_,eq⟩ := factored x regularSites depth Q proper loc
    exact ⟨u,eq⟩
  have weight : weightedSupportDegree Q w ≤ (old+s*(WF-(w-1)))+extra*rho.natDegree := by
    have h : weightedSupportDegree Q w≤W+s*(WF-(w-1)) := by
      simpa only [one_mul] using
        weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
    omega
  obtain ⟨U,un,eq,deg,wt,zs,ords,drop⟩ := exterior_clean6411 rho pn x regularSites depth extra w _
    (T+s*H) away Q proper oldLoc extDiv weight zcap
  refine ⟨U,excluded,un,deg.trans qcap,loss,zs,wt,?_,?_⟩
  · intro i
    have h : resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i) := (ordGE_iff proper _ _ _).mp (ordR i)
    have t := ords i (y i)
    omega
  · intro z hz P fits pd onF agree cop load
    have load' : old<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) := by
      refine load.trans_le (Finset.sum_le_sum ?_)
      intro i _
      by_cases h : i∈fits
      · simp only [ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
      · simp only [ite_eq_right h,ite_eq_right (fun e => h ((agree i).mpr e)),le_refl]
    exact drop z P (captures z hz P pd onF cop (by omega))

open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback B6402ExceptionalSupport
variable [Fintype E]
private theorem exterior_generic_power6411 (n : ℕ) (h : n≤5) :
    Bounds ((X:Fibre K)^n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
  rw [←map_pow,coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

theorem interpolate_cleared_exterior6411 {w W WF s q T H J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB ∨ J+s≤JB)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (hy : ∀ i,(y i).natDegree≤q)
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (L : E→Fibre K) (db : E→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (er5 : ∀ i,er i≤5) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (depthE old : ℕ)
    (wide : W=old+2*depthE*rho.natDegree)
    (jetFactor : ∀ u : Global K w W s q T, (changedOrdinate (shearRatio d) (source q T u)).natDegree≤J →
      exteriorTests6411 F rho depthE J (T+s*H) u=0 →
      spatialEmbed6411 (rho^(2*depthE)) ∣ resultant F (source q T u) 1 s)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows E s JB T H be)+Fintype.card (ExteriorTests depthE J s (T+s*H) rho.natDegree)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤J+4*s ∧
      excluded.card≤Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤old+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩ := interpolate_with_exterior_rows6411 hw hs hH hJB x y hy k m reg ex br (fun r => m (reg r)) be
    fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X:Fibre K)^er i) L db hd hLne
    (fun i => exterior_generic_power6411 (er i) (er5 i)) hL (exteriorTests6411 F rho depthE J (T+s*H)) surplus
  have gs := (source_bounds ((by decide : 0<1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree≤J+4*s :=
    B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2*depthE) old wide (jetFactor u capG paid) proper bound primary rtests L exForm etests


#print axioms interpolate_cleared_exterior6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

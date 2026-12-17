import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.TailInterp49
import ProximityPrize.SubmissionBinaryLower.BlockZ50Interpolation
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def tailBillZ50 (s J T H depth d:ℕ):ℤ:=
  ∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))

def tailDebtZ50 (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
  if c=2 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.u 4 else
  if c=4 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0

def classDebtZ50 (p:Plan) (q H:ℕ) (n:Fin 6→ℕ):ℤ:=
  ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)

theorem tail_bill_boundZ50 (s J T H depth d:ℕ) (hT:H≤ T) (hJ:d≤ J):
    (∑ i:Fin depth,(((testBox49 s J T H i.val).card:ℤ)-(auxBox49 s J T H d i.val).card))≤
      tailBillZ50 s J T H depth d:=by
  unfold tailBillZ50
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  unfold testBox49 auxBox49
  rw [card_box,card_box]
  have h:H≤ T+i.val*H:=hT.trans (Nat.le_add_right ..)
  have j:d≤ J+5*i.val:=hJ.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h,Nat.cast_sub j]
  have nn:0≤((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
  nlinarith only [nn]

private theorem class_regular {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
    i∈regularSites f↔pointClass f i=1∨pointClass f i=3:=by
  interval_cases k:f.k i <;> by_cases ex:exceptional f i <;> simp [regularSites,pointClass,k,ex]

private theorem class_exceptional {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
    i∈exceptionalSites f↔pointClass f i=2∨pointClass f i=4:=by
  interval_cases k:f.k i <;> by_cases ex:exceptional f i <;> simp [exceptionalSites,pointClass,k,ex]

private theorem class_tail_values {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
    (cap:f.k i≤3) (ex:i∈exceptionalSites f):
    (pointClass f i=2∧tailDegree f i=4)∨(pointClass f i=4∧tailDegree f i=1):=by
  have h:=(Finset.mem_filter.mp ex).2
  rcases h.1 with one|two
  · exact Or.inl ⟨by simp [pointClass,one,h.2],by simp [tailDegree,one]⟩
  · exact Or.inr ⟨by simp [pointClass,two,h.2],by simp [tailDegree,two]⟩

private theorem cast_sum_sub {J:Type*} [Fintype J] (a b:J→ℕ):
    ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
  simp only [Nat.cast_sum,Finset.sum_sub_distrib]

theorem native_debt_leZ50 {u₀ u₁:I→ K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q)
    (cap: ∀ i,f.k i≤3) (H:ℕ) (hT:H≤ q*p.seed) (Jroom:4≤ p.J+p.s)
    (roomA: ∀ i,q*(p.s+2*primary p f i)≤ q*p.seed+1)
    (roomB: ∀ i,q*(p.s-1+2*(primary p f i-f.k i))≤ q*p.seed-H+1):
    let T:=q*p.seed
    let R:= ↥(regularSites f)
    let E:= ↥(exceptionalSites f)
    ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
      (∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ)+
      Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val))-
      Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
      classDebtZ50 p q H (classCount f):=by
  classical
  let T:=q*p.seed
  let R₀:=regularSites f
  let E₀:=exceptionalSites f
  let R:= ↥R₀
  let E:= ↥E₀
  have pFee (i:I):
      (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
        Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i):=by
    have A:=seeds_exact (primary p f i) p.s q T (roomA i)
    have B:=seeds_exact (primary p f i-f.k i) (p.s-1) q (T-H) (roomB i)
    obtain ⟨k,_,pri⟩:=classify_site p f i (cap i)
    unfold primaryDebt
    rw [k,pri]
    dsimp only [T] at A B ⊢
    zify [hT] at A B
    omega
  have rFee (i:I) (hi:i∈R₀):
      (Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):ℤ)=
        regularDebt p q H (pointClass f i):=by
    have selection:=(class_regular f i (cap i)).mp hi
    obtain ⟨o,m,pri⟩:=classify_site p f i (cap i)
    unfold regularDebt primaryTest
    rw [ite_eq_left selection,m,pri,←o]
    rcases selection with eq|eq <;> simp [eq,classOrder,T]
  have rZero (i:I) (hi:i∉R₀):regularDebt p q H (pointClass f i)=0:=by
    exact ite_eq_right (fun h=> hi ((class_regular f i (cap i)).mpr h))
  have eFee (i:I) (hi:i∈E₀):
      tailBillZ50 p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=tailDebtZ50 p q H (pointClass f i):=by
    obtain ⟨_,m,_⟩:=classify_site p f i (cap i)
    rcases class_tail_values f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [←m,a,b] <;> simp [tailDebtZ50,classMiss,T]
  have eZero (i:I) (hi:i∉E₀):tailDebtZ50 p q H (pointClass f i)=0:=by
    have off: ¬(pointClass f i=2∨pointClass f i=4):=
      fun h=> hi ((class_exceptional f i (cap i)).mpr h)
    simp [tailDebtZ50,(not_or.mp off).1,(not_or.mp off).2]
  have regEq:((∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i):=by
    simp only [Nat.cast_sum]
    rw [Finset.sum_coe_sort R₀
      (fun r:I=> (Fintype.card (B6402RegularSystem.Tests (primaryTest p f r) p.s (missed p f r) p.J
        (T+p.s*H)):ℤ))]
    calc
      _=∑ i∈R₀,regularDebt p q H (pointClass f i):=Finset.sum_congr rfl rFee
      _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> rZero i hi)
  have exLe:(Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val)):ℤ)-
      Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
        ∑ i,tailDebtZ50 p q H (pointClass f i):=by
    simp only [ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
      ←Finset.sum_sub_distrib]
    calc
      _≤∑ i:E,tailDebtZ50 p q H (pointClass f i.val):=by
        apply Finset.sum_le_sum
        intro i _
        apply (tail_bill_boundZ50 p.s (p.J+p.s) T H _ _ hT
          ((show tailDegree f i.val≤4 by unfold tailDegree;split_ifs <;> decide).trans Jroom)).trans
        rw [eFee i.val i.property]
      _ = ∑ i∈E₀,tailDebtZ50 p q H (pointClass f i):=
        Finset.sum_coe_sort E₀ (fun i:I=> tailDebtZ50 p q H (pointClass f i))
      _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> eZero i hi)
  have pEq:((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
      ∑ i,primaryDebt p q H (pointClass f i):=by
    rw [cast_sum_sub]
    exact Finset.sum_congr rfl (fun i _=> pFee i)
  dsimp only
  dsimp only [T] at pEq regEq exLe
  rw [pEq,regEq]
  unfold classDebtZ50
  rw [←sum_class f (fun c=> primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)]
  simp only [Finset.sum_add_distrib]
  linarith only [exLe]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker

open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index

private theorem exterior_generic_power6419 {K₀:Type} [Field K₀] [CharP K₀ 2] (n:ℕ) (h:n≤5):
    Bounds ((X:Fibre K₀)^n) 0 5 0:=by
  have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K₀)) 0 1 0:=
    B6402LocalSupport.ordinate
  have b:=(o.pow n) 0
  change Bounds (((Polynomial.C (X:Fibre K₀))^n).coeff 0) _ _ _ at b
  rw [← map_pow,coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

/-- Cleared exterior interpolation using `ExteriorTests2` (`2*h` slope from `JetCap1`). -/
theorem interpolate_cleared_exterior6419Z50 {K₀:Type} [Field K₀] [CharP K₀ 2]
    {I₀ R E:Type*} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype E]
    {w W WF s q T H J JB:ℕ}
    (hw:1 < w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w - 1)≤ JB∨J+s≤ JB)
    (x:I₀ ↪ K₀) (y:I₀→K₀[X]) (reg:R→I₀) (ex:E→I₀)
    (regularSites:Finset I₀) (depth:ℕ)
    (k m b:I₀→ℕ) (br:R→ℕ) (be er:E→ℕ)
    (cover: ∀ i∈regularSites, ∃ r,reg r=i∧br r=depth)
    (mark: ∀ i,b i≠0 →
      (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
    (fc:KerDIdx w WF 1→K₀[X]) (F:ContactPoly (Polynomial K₀))
    (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
    (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
    (fweight:wdeg w F≤ WF) (hwf:w - 1≤ WF)
    (quartic:(F.coeff 1).natDegree=4)
    (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg: ∀ j,(F.coeff j).natDegree≤5)
    (hirrK:Irreducible (liftCRat F))
    (exactOrd: ∀ i, ∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
    (hy: ∀ i,(y i).natDegree≤ q)
    (d:K₀[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
    (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
    (kreg: ∀ r,k (reg r)=2)
    (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (L₀:E→Fibre K₀) (db:E→ℕ)
    (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L₀ i≠0)
    (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L₀ i) 0 (db i) H)
    (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=(X:Fibre K₀)^(er r)*L₀ r)
    (rho:K₀[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (depthE old:ℕ)
    (wide:W=old+2*depthE*rho.natDegree)
    (jetFactor: ∀ u:Global K₀ w W s q T,(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J →
      exteriorTests2 F rho depthE J (T+s*H) u=0 →
      spatialEmbed6411 (rho^(2*depthE)) ∣ resultant F (source q T u) 1 s)
    (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
    (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
        (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
        Fintype.card (ExceptionalRows49 E s JB T H be) +
        Fintype.card (ExteriorTests2 depthE J s (T+s*H) rho.natDegree) +
        Fintype.card (GradedSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
        (∑ i,Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns49 E s JB T H be db)):
    ∃ (Q':BiPoly (Polynomial K₀)) (excluded:Finset K₀),Q'≠0∧Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ old+s*(WF - (w - 1)) ∧
      (∀ i,resultantOrder (m i) (k i) s ≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z ∉ excluded, ∀ (P:K₀[X]) (fits:Finset I₀),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old < (∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0:=by
  obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩:=
    interpolate_with_exterior_rows6411Z50 hw hs hH hJB x y hy k m reg ex br (fun r=> m (reg r)) be
      fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K₀)^er i) L₀ db hd hLne
      (fun i=> exterior_generic_power6419 (er i) (er5 i)) hL bad0 (exteriorTests2 F rho depthE J (T+s*H)) surplus
  have gs:=(source_bounds ((by decide:0 < 1).trans hw) u).2.1
  have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
    B6407GradedShear.native_resultant_cap (R:=K₀[X][X]) (F:=FractionRing K₀[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2*depthE) old wide
    (jetFactor u capG paid) proper bound primary rtests L₀ exForm etests

end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end

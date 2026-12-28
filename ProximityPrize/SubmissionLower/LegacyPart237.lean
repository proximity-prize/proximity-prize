import ProximityPrize.SubmissionLower.CrossingCharts
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import ProximityPrize.SubmissionLower.LegacyPart234

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart237
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960MarkedPhysicalRows
section Merged_R6960MarkedPoleFamily
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests
open RetainedSurfaceClass RetainedTwistedRestriction Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation BigOperators
local instance : DecidableEq L := Classical.decEq _
variable (E:Type) [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def denominator (T:Finset L) : Tor E:=∏z∈T,cut E true z
def chartDenom (T:Finset L) (s:Chart) : E:=∏z∈T,algebraMap (baseChart s) E (zcut s z)
def controlled (i:ℕ) (T:Finset L) (v:E) : Prop :=
  ∀s,Regular s i (chartDenom E T s*v)
theorem denom_integral (T:Finset L) (s:Chart) : IsIntegral (baseChart s) (chartDenom E T s) := by
  unfold chartDenom
  rw [←map_prod];exact isIntegral_algebraMap
private theorem eval_cut (z y:L) : red E true z (cut E true y)=algebraMap L (Axis E true z) (z-y) := by
  have src:cut E true y=torVar E true false-algebraMap L (Tor E) y := by
    apply Subtype.ext;exact map_sub (algebraMap ChartField E) _ _
  rw [src, map_sub, fixed_value, map_sub]
  exact congrArg (fun a => algebraMap L (Axis E true z) z - a)
    ((Ideal.Quotient.mkₐ L (axisIdeal E true z)).commutes y)
private theorem denom_value (T:Finset L) (z:L) :
    Ideal.Quotient.mk (axisIdeal E true z) (denominator E T)=algebraMap L (Axis E true z) (∏y∈T,(z-y)) := by
  rw [denominator,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun y _=>eval_cut E z y)
theorem denom_zero (T:Finset L) (z:L) (hz:z∈T) :
    Ideal.Quotient.mk (axisIdeal E true z) (denominator E T)=0 := by
  rw [denom_value,Finset.prod_eq_zero (f:=fun u:L=>z-u) hz (sub_self z),map_zero]
private theorem cancel_one {T:Finset L} {z:L} (mem:z∈T) (v:E) :
    ((denominator E T:E))*(v/ι (divisor true z))=(denominator E (T.erase z):E)*v := by
  have dn : (ι (divisor true z):E)≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne true z)
  rw [show denominator E T=cut E true z*denominator E (T.erase z) from (Finset.mul_prod_erase _ _ mem).symm]
  change (ι (divisor true z)*(denominator E (T.erase z):E))*(v/ι (divisor true z))=_
  field_simp
private theorem cleared_charts (i:ℕ) {T:Finset L} {z:L} (mem:z∈T) (s:Chart) (v:E)
    (reg:Regular s i v) : Regular s i (chartDenom E T s*(v/ι (divisor true z))) := by
  let F:=localFrame s true
  have dn : (ι (divisor true z):E)≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne true z)
  have atBase:F⁻¹∈baseChart s := by
    have h:chartCoordinate s.2 scalarCoordinate∈baseChart s:=Subring.subset_closure (Or.inr (Or.inr rfl))
    by_cases ht:s.2=true <;> simp [F,localFrame,axisBit,coordinate,ht,chartCoordinate] at * <;> assumption
  have inv:IsIntegral (baseChart s) (ι (F⁻¹):E) := isIntegral_algebraMap (x:=(⟨_,atBase⟩:baseChart s))
  have eq:chartDenom E T s=ι (divisor true z)/ι F*chartDenom E (T.erase z) s := by
    rw [show chartDenom E T s=algebraMap (baseChart s) E (zcut s z)*chartDenom E (T.erase z) s from
      (Finset.mul_prod_erase _ _ mem).symm]
    change ι (zcut s z:ChartField)*_=_
    rw [zcut_value,map_div₀]
  change IsIntegral _ ((fr s)⁻¹^i*(chartDenom E T s*(v/ι (divisor true z))))
  rw [eq]
  have algebra : (fr s)⁻¹^i*(ι (divisor true z)/ι F*chartDenom E (T.erase z) s*(v/ι (divisor true z)))=
      chartDenom E (T.erase z) s*ι F⁻¹*((fr s)⁻¹^i*v) := by
    rw [map_inv₀]; field_simp [dn,(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s true)] <;> ring
  rw [algebra];exact ((denom_integral E _ _).mul inv).mul reg
private theorem scaled_sum {J:Type} [Fintype J] (p:J→Chart→E) (s:Chart) (d:J→L) :
    principalValue p s d=∑j,(ι (constants (d j)))*p j s := by
  classical
  simp [principalValue,Basis.constr_apply_fintype,Algebra.smul_def];rfl
theorem lift_fibres [FiniteDimensional ChartField E] (i n:ℕ) (budget:Budget E i n)
    (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
    (v:∀z:T,J z→Axis E true z.val)
    (regular:∀ (z:T) (j:J z),FibreSection (E:=E) i z.val (v z j)) (independent:∀z,LinearIndependent L (v z)) :
    ∃ D:Submodule L ((Σz:T,J z)→L), ∃ lift:D→ₗ[L]E,
      (∑z:T,Fintype.card (J z))≤n+finrank L D ∧ (∀d,controlled E i T (lift d)) ∧
      (∀ d, IsIntegral torus (lift d) → d=0) ∧
      ∀d:D,∃w:Tor E, w.val=(denominator E T:E)*lift d ∧
        ∀z:T,red E true z.val w=(∏ y∈T.erase z.val,(z.val-y)) • (∑j:J z,(d.val ⟨z,j⟩) • v z j) := by
  classical
  let Id:=Σz:T,J z
  choose W reg values compat using fun u:Id=>word_principal_parts (E:=E) i u.1.val (nz _ u.1.property) (v u.1 u.2) (regular u.1 u.2)
  let p (j:Id) (s:Chart):E:=(W j s:E)/ι (divisor true j.1.val)
  obtain ⟨D,lift,dim,part⟩:=lift_principal_parts (J:=Id) (E:=E) i n budget p compat
  have controls (d:D) (s:Chart): Regular s i (chartDenom E T s*lift d) := by
    let M:=chartDenom E T s
    let P:=principalValue p s d.val
    have hc : IsIntegral (baseChart s) ((fr s)⁻¹^i*(P-lift d)):=part d s
    have total : Regular s i (M*P) := by
      change IsIntegral _ ((fr s)⁻¹^i*(M*principalValue p s d.val))
      rw [scaled_sum,Finset.mul_sum,Finset.mul_sum]
      apply IsIntegral.sum;intro j _
      have sc:IsIntegral (baseChart s) (ι (constants (d.val j)):E) :=
        isIntegral_algebraMap (x:=(⟨_,chart_constant s (d.val j)⟩:baseChart s))
      have term:=sc.mul (cleared_charts E i j.1.property s (W j s:E) (reg j s))
      convert term using 1 <;> ring
    convert total.sub ((denom_integral E T s).mul hc) using 1 <;> ring
  have residues (d:D) : ∃w:Tor E,w.val=(denominator E T:E)*lift d ∧
      ∀z:T,red E true z.val w=(∏y∈T.erase z.val,(z.val-y)) • (∑j:J z,(d.val ⟨z,j⟩) • v z j) := by
    let a:Chart:=(false,false)
    let rem := principalValue p a d.val-lift d
    have remInt : IsIntegral torus rem := order_mono (base_torus a) (by
      simpa [a,Regular,fr,localFrame,axisBit] using part d a)
    let R:Tor E:=⟨rem,remInt⟩
    let w:Tor E:=(∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a))-denominator E T*R
    have sum_eq : (denominator E T:E)*principalValue p a d.val =
        ((∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a):Tor E):E) := by
      rw [scaled_sum,Finset.mul_sum]
      have castSum (f:Id→Tor E) : ((∑j,f j : Tor E):E)=∑j,(f j:E) := map_sum (Tor E).val f Finset.univ
      rw [castSum]
      apply Finset.sum_congr rfl;intro j _
      change (denominator E T:E)*(ι (constants (d.val j))*p j a)=ι (constants (d.val j))*(_*_)
      rw [mul_left_comm];exact congrArg (ι (constants (d.val j))*·) (cancel_one E j.1.property _)
    refine ⟨w,?_,fun z=>?_⟩
    · change ((∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a):Tor E):E)-(denominator E T:E)*rem=_
      rw [←sum_eq];dsimp [rem];ring
    · let π:=Ideal.Quotient.mk (axisIdeal E true z.val)
      have vanish : π (denominator E T)=0 := denom_zero E T z.val z.property
      change π w=_
      simp only [w,map_sub,map_mul,map_sum,vanish,zero_mul,sub_zero]
      rw [Fintype.sum_sigma (fun j:Σz:T,J z=>π (d.val j • (denominator E (T.erase j.1.val)*W j a)))]
      rw [Finset.sum_eq_single z]
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (red E true z.val) (d.val ⟨z,j⟩ • (denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
        rw [map_smul]
        change _ • (π (denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
        rw [map_mul,show π (W ⟨z,j⟩ a)=v z j from values ⟨z,j⟩ a]
        have weight := denom_value E (T.erase z.val) z.val
        change π (denominator E (T.erase z.val))=_ at weight
        rw [weight,←Algebra.smul_def,smul_comm]
      · intro other _ ne
        apply Finset.sum_eq_zero;intro j _
        change red E true z.val (_ • (denominator E (T.erase other.val)*W ⟨other,j⟩ a))=0
        rw [map_smul];change _ • π (_*_) = 0
        have vz : π (denominator E (T.erase other.val))=0 :=
          denom_zero E _ _ (Finset.mem_erase.mpr ⟨Ne.symm (Subtype.val_injective.ne ne),z.property⟩)
        rw [map_mul,vz,zero_mul,smul_zero]
      · simp
  refine ⟨D,lift,by simpa only [Id,Fintype.card_sigma] using dim,controls,?_,residues⟩
  intro d noPole
  obtain ⟨w,eq,test⟩:=residues d
  have exactValue : w=denominator E T*(⟨lift d,noPole⟩:Tor E) := Subtype.ext eq
  apply Subtype.ext
  funext j
  obtain ⟨z,j⟩:=j
  have weight:(∏y∈T.erase z.val,(z.val-y))≠0 := Finset.prod_ne_zero_iff.mpr (fun y hy=>sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
  have zero:=test z
  rw [exactValue] at zero
  change Ideal.Quotient.mk _ (_*_)=_ at zero
  rw [map_mul,denom_zero E T z.val z.property,zero_mul] at zero
  let c:=∏y∈T.erase z.val,(z.val-y)
  have cleared:=congrArg (fun a:Axis E true z.val=>c⁻¹ • a) zero.symm
  change c⁻¹ • (c • (∑j:J z,d.val ⟨z,j⟩ • v z j))=c⁻¹ • 0 at cleared
  rw [smul_smul,inv_mul_cancel₀ weight,one_smul,smul_zero] at cleared
  exact Fintype.linearIndependent_iff.mp (independent z) _ cleared j
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPoleFamily
section Merged_R6960MarkedFunctionSpace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus RetainedSurfaceClass
open RetainedTwistedRestriction Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation BigOperators
open Lower6960.MarkedEvaluation (denom_integral denom_zero)
open Lower6960.RetainedSurfaceClass (finite_along)
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def Column (i:ℕ) (T:Finset L) (ordinate:Tor E) (word:L→Tor E) (v:E) : Prop :=
  controlled E i T v ∧ ∃ u:Tor E,u.val=(denominator E T:E)*v ∧
    ∀z∈T, cut E true z∣(ordinate-word z)*u
private def xpow (n:ℕ) : Tor E := (torVar E false false)^n
private theorem xpow_control (T:Finset L) {j i:ℕ} (degree : j ≤ i) : controlled E i T (xpow (E:=E) j:E) := by
  intro s
  have mem:chartCoordinate s.1 RatFunc.X∈baseChart s := Subring.subset_closure (Or.inr (Or.inl rfl))
  let Xv:E:=ι RatFunc.X
  have nn:Xv≠0:=(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr RatFunc.X_ne_zero
  have ordinary:IsIntegral (baseChart s) ((fr s:E)⁻¹^i*Xv^j) := by
    by_cases h:s.1=true
    · have z:IsIntegral (baseChart s) Xv⁻¹ := by
        have p:IsIntegral (baseChart s) (ι (chartCoordinate s.1 RatFunc.X):E) :=
          isIntegral_algebraMap (x:=(⟨_,mem⟩:baseChart s))
        simpa only [h,chartCoordinate,ite_true,map_inv₀] using p
      have eq:(fr s:E)=Xv := by simp [fr,localFrame,axisBit,coordinate,h,Xv]
      rw [eq,←Nat.sub_add_cancel degree,pow_add,mul_assoc,←mul_pow,inv_mul_cancel₀ nn,one_pow,mul_one]
      exact z.pow _
    · have eq:(fr s:E)=1 := by simp [fr,localFrame,axisBit,coordinate,h]
      rw [eq,inv_one,one_pow,one_mul]
      have p:IsIntegral (baseChart s) (ι (chartCoordinate s.1 RatFunc.X):E) :=
        isIntegral_algebraMap (x:=(⟨_,mem⟩:baseChart s))
      exact (show IsIntegral (baseChart s) Xv by simpa [chartCoordinate,h,Xv] using p).pow _
  change IsIntegral _ ((fr s)⁻¹^i*(chartDenom E T s*Xv^j))
  rw [mul_left_comm];exact (Lower6960.MarkedEvaluation.denom_integral E T s).mul ordinary
private theorem xpow_independent (a:ℕ) : LinearIndependent L (fun j:Fin a=>(xpow (E:=E) j.val:E)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff eq j
  let P:(Polynomial L):=∑h:Fin a,Polynomial.monomial h.val (coeff h)
  let eval: (Polynomial L)→+*E := (algebraMap ChartField E).comp ((MonicChartProbes.planeMap (false,false)).comp
    (Polynomial.mapRingHom (C:L→+*(Polynomial L))))
  have injective:Function.Injective eval := (algebraMap ChartField E).injective.comp
    ((MonicChartProbes.planeMap_injective _).comp (Polynomial.map_injective _ C_injective))
  have zero:eval P=0 := by
    rw [show eval P=∑h,eval (Polynomial.monomial h.val (coeff h)) from map_sum ..]
    apply Eq.trans _ eq
    apply Finset.sum_congr rfl; intro h _
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change ι (MonicChartProbes.planeMap (false,false) ((C (coeff h)).map C)) *
      ι (MonicChartProbes.planeMap (false,false) ((Polynomial.X:(Polynomial L)).map C))^h.val=_
    rw [Polynomial.map_C,map_X,MonicChartProbes.planeMap_constants,MonicChartProbes.planeMap_abscissa]
    rfl
  have poly := (map_eq_zero_iff _ injective).mp zero
  have c:=congrArg (fun p:(Polynomial L)=>p.coeff j.val) poly
  simpa [P,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff] using c
theorem family_from_fibres [FiniteDimensional ChartField E] (i n:ℕ) (budget:Budget E i n)
    (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
    (v:∀z:T,J z→Axis E true z.val) (regular:∀(z:T)(j:J z),FibreSection (E:=E) i z.val (v z j))
    (independent:∀z,LinearIndependent L (v z))
    (ordinate:Tor E) (word:L→Tor E)
    (sheet:∀(z:T)(j:J z), red E true z.val (ordinate-word z.val)*v z j=0) :
    ∃ m:ℕ, ∃ functions:Fin m→E, LinearIndependent L functions ∧
      (∀j,Column i T ordinate word (functions j)) ∧
      (∑z:T,Fintype.card (J z))+(i+1)≤n+m := by
  classical
  obtain ⟨D,lift,size,regularLift,poles,residue⟩:=lift_fibres E i n budget T nz J v regular independent
  let B:=Module.finBasis L D
  have indep:LinearIndependent L (fun j=>lift (B j)) :=
    B.linearIndependent.map' lift (LinearMap.ker_eq_bot'.mpr (fun d h=>poles d (h ▸ isIntegral_zero)))
  let a:=i+1
  let u (j:Fin a) : E:=(xpow (E:=E) j.val:E)
  let f:=Sum.elim u (fun j=>lift (B j))
  have li:LinearIndependent L f := by
    refine LinearIndependent.sum_type (R:=L) (M:=E) (v:=u) (v':=fun j=>lift (B j))
      (xpow_independent (E:=E) a) indep ?_
    rw [Submodule.disjoint_def]
    intro w ordinary lifted
    have int:IsIntegral torus w := by
      clear lifted
      induction ordinary using Submodule.span_induction with
      | mem v h=>obtain ⟨j,rfl⟩:=h;exact (xpow (E:=E) j.val).property
      | zero=>exact isIntegral_zero
      | add _ _ _ _ h q=>exact h.add q
      | smul c v _ h=>
        have sc:IsIntegral torus (ι (constants c):E):=isIntegral_algebraMap (x:=(⟨_,
          base_torus (false,false) (chart_constant _ c)⟩:torus))
        exact sc.mul h
    have le: Submodule.span L (Set.range (fun j=>lift (B j)))≤lift.range :=
      Submodule.span_le.mpr (fun _ ⟨j,eq⟩=>⟨B j,eq⟩)
    obtain ⟨d,rfl⟩:=le lifted
    rw [poles d int,map_zero]
  have on (j) : Column i T ordinate word (f j) := by
    cases j with
    | inl j =>
      refine ⟨xpow_control T (show j.val ≤ i by have := j.isLt;dsimp [a] at this;omega),
        denominator E T*xpow j.val,rfl,?_⟩
      intro z hz
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I:=axisIdeal E true z)).mp
      rw [map_mul,map_mul,Lower6960.MarkedEvaluation.denom_zero E T z hz,zero_mul,mul_zero]
    | inr j =>
      obtain ⟨w,eq,redW⟩:=residue (B j)
      refine ⟨regularLift (B j),w,eq,?_⟩
      intro z hz
      let zz:T:=⟨z,hz⟩
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I:=axisIdeal E true z)).mp
      rw [map_mul]
      change red E true z (ordinate-word z)*red E true z w=0
      rw [redW zz,mul_smul_comm,Finset.mul_sum]
      have sumzero : (∑ l:J zz,red E true z (ordinate-word z)*((B j).val ⟨zz,l⟩ • v zz l))=0 := by
        apply Finset.sum_eq_zero; intro l _
        rw [mul_smul_comm];change _ • (red E true zz.val (ordinate-word zz.val)*v zz l)=0
        rw [sheet zz l,smul_zero]
      rw [sumzero,smul_zero]
  let index:=Fintype.equivFin ((Fin a)⊕(Fin (finrank L D)))
  refine ⟨_,fun i=>f (index.symm i),li.comp _ index.symm.injective,fun i=>on _,?_⟩
  simp only [Fintype.card_sum,Fintype.card_fin]
  exact (Nat.add_le_add_right size a).trans_eq (by omega)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedFunctionSpace
section Merged_R6960MarkedColumnPlace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent ChartOverlapTests RetainedRestrictionTorus RetainedSurfaceClass RetainedTwistedRestriction
open Polynomial Finset Algebra
open scoped Polynomial BigOperators Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation
open scoped Lower6960.MonicChart
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority := 2200) : Algebra (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) (RatFunc Scalar))
local instance (priority := 2200) : SMul (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) ChartField).toSMul
open Lower6960.MarkedEvaluation (leading_unit integral_infty)
variable {E Ω:Type} [Field E] [Field Ω] [Algebra ChartField E] [Algebra ChartField Ω]
variable [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) ChartField Ω]
local notation "ι" => algebraMap ChartField Ω
local notation "poly" => algebraMap (Polynomial Scalar) ChartField
local notation "jo" => algebraMap (Polynomial Scalar) Ω
variable (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap ChartField E a)=algebraMap ChartField Ω (rowBase c a))
private theorem row_cut (z:L) : rowBase c (divisor true z)=poly (Polynomial.X-C (inner z)) := by
  change rowBase c (scalarCoordinate-constants z)=_
  rw [map_sub,row_parameter,row_constant,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C];rfl
private theorem pole_image (T:Finset L) :
    polePolynomial (T.image inner)=∏z∈T,(Polynomial.X-C (inner z)) := by
  classical
  exact Finset.prod_image (f:=fun z:Scalar=>Polynomial.X-C z) (fun _ _ _ _ h=>inner.injective h)
include base in
theorem mapped_denom (T:Finset L) (b:Bool) :
    ev (chartDenom E T (false,b))=jo (polePolynomial (T.image inner))/
      (if b then ι RatFunc.X else 1)^T.card := by
  classical
  rw [chartDenom,map_prod,pole_image,map_prod,←Finset.prod_const,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro z _
  change ev (algebraMap ChartField E (zcut (false,b) z:ChartField))=_
  rw [base,zcut_value,map_div₀,map_div₀,row_cut,←IsScalarTower.algebraMap_apply]
  cases b <;> simp [localFrame,axisBit,coordinate,row_parameter]
include base in
theorem mapped_finite {i:ℕ} {T:Finset L} {v:E} (reg:controlled E i T v) :
    IsIntegral (Polynomial Scalar) (jo (polePolynomial (T.image inner))*ev v) := by
  have h:IsIntegral (baseChart (false,false)) (chartDenom E T (false,false)*v) := by
    simpa [Regular,fr,localFrame,axisBit] using reg (false,false)
  have v':=integral_section c _ ev base (IsFractionRing.injective (Polynomial Scalar) ChartField) (fun _ h=>finite_base c h) h
  simpa only [map_mul,mapped_denom c ev base,Bool.false_eq_true,ite_false,one_pow,div_one] using v'
include base in
theorem mapped_infty [FiniteDimensional ChartField Ω]
    [Algebra (SheetNorm.Infinity Scalar) Ω] [IsScalarTower (SheetNorm.Infinity Scalar) ChartField Ω]
    {i:ℕ} {T:Finset L} {v:E} (reg:controlled E i T v) :
    IsIntegral (SheetNorm.Infinity Scalar) (ev v) := by
  classical
  let D:=polePolynomial (T.image inner)
  have d:D.natDegree=T.card := (polePolynomial_degree _).trans (card_image_of_injective _ inner.injective)
  have h:IsIntegral (baseChart (false,true)) (chartDenom E T (false,true)*v) := by
    simpa [Regular,fr,localFrame,axisBit] using reg (false,true)
  have v':=integral_section c _ ev base (show Function.Injective (algebraMap (SheetNorm.Infinity Scalar) ChartField)
    from Subtype.val_injective) (fun _ h=>infinity_base c h) h
  rw [map_mul,mapped_denom c ev base,if_pos rfl] at v'
  have u:=Lower6960.MarkedEvaluation.leading_unit (K:=Scalar) D (polePolynomial_monic _).ne_zero
  have inv:=Lower6960.MarkedEvaluation.integral_infty (E:=Ω) u.2
  rw [map_inv₀,map_div₀,←IsScalarTower.algebraMap_apply,map_pow,d] at inv
  have nz:jo D/(ι RatFunc.X)^T.card≠0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap ChartField Ω).injective).mpr RatFunc.X_ne_zero))
    rw [IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω]
    exact (map_ne_zero_iff _ (algebraMap ChartField Ω).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (polePolynomial_monic _).ne_zero)
  change IsIntegral (SheetNorm.Infinity Scalar) ((jo D/(ι RatFunc.X)^T.card)*ev v) at v'
  have t:=inv.mul v';rwa [←mul_assoc,inv_mul_cancel₀ nz,one_mul] at t
private def boundaryPolynomial (c:L) : (Polynomial Scalar) := C (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)*Polynomial.X
private theorem row_boundary : rowBase c (boundary (false,false) (true,true))=poly (boundaryPolynomial c) := by
  change rowBase c (RatFunc.X*scalarCoordinate)=_
  rw [map_mul,row_abscissa,row_parameter,boundaryPolynomial,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_add]
  rfl
include base in
theorem torus_mem {z:Scalar} (P:MarkPlace Scalar Ω z) (nz:z≠0) (v:Tor E) : ev (v:E)∈P.V := by
  classical
  obtain ⟨n,regular⟩:=clear_torus (false,false) (v:E) v.property
  have fd:=integral_section c _ ev base (IsFractionRing.injective (Polynomial Scalar) ChartField) (fun _ h=>finite_base c h) regular
  let p:=boundaryPolynomial c
  have hn: (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)≠0 := by
    change algebraMap (Polynomial L) Scalar Polynomial.X+algebraMap (Polynomial L) Scalar (C c)≠0
    rw [←map_add];exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_add_C_ne_zero _)
  have unit:IsUnit (P.lift p) := P.lift_unit (by simpa [p,boundaryPolynomial] using mul_ne_zero hn nz)
  have scaled:=P.integral_mem fd
  rw [map_mul,map_pow,base,show opposite (false,false)=(true,true) from rfl,row_boundary,←P.value] at scaled
  obtain ⟨u,hu⟩:=unit
  let undo: P.V:=↑(u⁻¹)^n
  have val:((undo:P.V):Ω)*(P.lift p:Ω)^n=1 := by
    rw [←hu];change ((↑(u⁻¹):P.V):Ω)^n*((↑u:P.V):Ω)^n=1
    have iu : ((↑(u⁻¹):P.V):Ω)*((↑u:P.V):Ω)=1 := congrArg (fun w:P.V=>(w:Ω)) u.inv_mul
    rw [←mul_pow,iu,one_pow]
  change (P.lift p:Ω)^n * ev (v:E)∈P.V at scaled
  have m:=P.V.toSubring.mul_mem undo.property scaled
  rw [←mul_assoc,val,one_mul] at m
  exact m
def mapped_torus (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap ChartField E a)=ι (rowBase c a))
    (z:Scalar) (P:MarkPlace Scalar Ω z) (nz:z≠0) : Tor E→+*P.V :=
  (ev.comp (Tor E).val.toRingHom).codRestrict P.V.toSubring (torus_mem c ev base P nz)
include base in
theorem local_cut (z:L) (P:MarkPlace Scalar Ω (inner z)) (nz:inner z≠0) :
    mapped_torus c ev base _ P nz (cut E true z)=P.pi := by
  apply Subtype.ext
  change ev (algebraMap ChartField E (divisor true z))=(P.lift (Polynomial.X-C (inner z)):Ω)
  rw [base,row_cut,P.value]
include base in
theorem local_annihilation (z:L) (P:MarkPlace Scalar Ω (inner z)) (nz:inner z≠0)
    (u o w:Tor E) (killed:cut E true z∣(o-w)*u) :
    P.pi∣(mapped_torus c ev base _ P nz o-mapped_torus c ev base _ P nz w)*mapped_torus c ev base _ P nz u := by
  have h:=map_dvd (mapped_torus c ev base _ P nz) killed
  rwa [local_cut,map_mul,map_sub] at h
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedColumnPlace
section Merged_R6960MarkedPhysicalRows
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent RetainedRestrictionTorus RetainedSurfaceClass RetainedTwistedRestriction
open Polynomial Finset Algebra Module
open scoped Polynomial BigOperators Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority := 2200) : SMul (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) ChartField).toSMul
variable {E Ω I J:Type} [Field E] [Field Ω] [Algebra ChartField E] [Algebra ChartField Ω]
  [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) ChartField Ω] [FiniteDimensional ChartField Ω] [IsGalois ChartField Ω]
  [Fintype I] [DecidableEq I]
local notation "G" => SheetNorm.Aut Scalar Ω
local notation "ι" => algebraMap ChartField Ω
local notation "jΩ" => algebraMap (Polynomial Scalar) Ω
private theorem same_denominator (T:Finset L) : (denominator E T:E)=chartDenom E T (false,false) := by
  change (Tor E).val (∏z∈T,cut E true z)=_
  rw [map_prod,chartDenom];apply Finset.prod_congr rfl;intro z _
  change algebraMap ChartField E (divisor true z)=algebraMap ChartField E (zcut (false,false) z:ChartField)
  rw [zcut_value,show localFrame (false,false) true=1 from rfl,div_one]
theorem actual_place_rows (T:Finset L) (i e:ℕ) (v:J→E) (o:Tor E) (word:L→Tor E)
    (cols:∀j,Column i T o word (v j))
    (c:I→L) (ev:I→(E→+*Ω)) (base:∀i a,ev i (algebraMap ChartField E a)=ι (rowBase (c i) a))
    (deg:∀i,(minpoly ChartField (ev i (o:E))).natDegree=e)
    (q:I→(Polynomial (Polynomial Scalar))) (root:∀i,(q i).eval₂ (algebraMap (Polynomial Scalar) Ω) (ev i (o:E))=0)
    (z:L) (hz:z∈T) (nz:inner z≠0) (place:MarkPlace Scalar Ω (inner z))
    (sep:∀i,((q i).map (evalRingHom (inner z))).Separable)
    (fixed:∀(g:G) i,g (ev i (word z:E))=ev i (word z:E)) :
    ∃ (A:G→Matrix I J place.V) (row:G→Finset I),
      (∀g i j,(A g i j:Ω)=g (jΩ (polePolynomial (T.image inner))*ev i (v j))) ∧
      (∀g,∀i∈row g,∀j,place.pi∣A g i j) ∧
      e*(∑g:G,(row g).card)=Fintype.card G*((e-1)*Fintype.card I) := by
  classical
  let emb (g:G) (i:I):=g.toRingHom.comp (ev i)
  have overBase (g:G) (i:I) (a:ChartField) : emb g i (algebraMap ChartField E a)=ι (rowBase (c i) a) :=
    (congrArg g (base i a)).trans (g.commutes _)
  let loc (g:G) (i:I):Tor E→+*place.V:=mapped_torus (c i) (emb g i) (overBase g i) _ place nz
  choose u val ann using fun j=>(cols j).2
  let A (g:G) : Matrix I J place.V:=fun i j=>loc g i (u j)
  have realized (g:G) (i:I) (j:J) : (A g i j:Ω)=g (jΩ (polePolynomial (T.image inner))*ev i (v j)) := by
    change g (ev i (u j:E))=_
    rw [val,same_denominator,map_mul,mapped_denom (c i) (ev i) (base i)]
    simp
  let y (i:I):Ω:=ev i (o:E)
  have locmem (i:I) (a:MulAction.orbit G (y i)) : a.val∈place.V := by
    obtain ⟨g,eq⟩:=a.property
    rw [←eq]
    exact (loc g i o).property
  let ys (i:I) (a:MulAction.orbit G (y i)):place.V:=⟨a.val,locmem i a⟩
  let qs (i:I):=(q i).map place.lift
  have vanish (i:I) (a:MulAction.orbit G (y i)) : (qs i).eval (ys i a)=0 := by
    apply Subtype.val_injective (p:=fun t:Ω=>t∈place.V)
    change place.V.subtype ((qs i).eval (ys i a))=0
    rw [←Polynomial.eval₂_at_apply,show qs i=(q i).map place.lift from rfl,eval₂_map]
    have maps:place.V.subtype.comp place.lift=jΩ := RingHom.ext (fun r=>
      (place.value r).trans (IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω r).symm)
    rw [maps]
    obtain ⟨g,eq⟩:=a.property
    change (q i).eval₂ jΩ a.val=0
    rw [←eq]
    have coeff:g.toRingHom.comp jΩ=jΩ := RingHom.ext (fun r=>by
      change g (jΩ r)=jΩ r;rw [IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω,g.commutes])
    have evq:=congrArg g.toRingHom (root i)
    rw [Polynomial.hom_eval₂,coeff,map_zero] at evq
    exact evq
  let words (i:I):place.V:=loc 1 i (word z)
  obtain ⟨row,off,count⟩:=actual_unmarked_rows e y deg place.V.subtype Subtype.val_injective qs
    (fun i=>place.separable (sep i)) ys (fun _ _=>rfl) vanish words place.pi A (by
      intro g i j
      have eq:words i=loc g i (word z) := Subtype.ext (fixed g i).symm
      rw [eq]
      exact local_annihilation (c i) (emb g i) (overBase g i) z place nz (u j) o (word z) (ann j z hz))
  exact ⟨A,row,realized,off,count⟩
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPhysicalRows
end ZMerged_R6960MarkedPhysicalRows
section ZMerged_R6960MarkedNativeNorm
section Merged_R6960MarkedFamilyFrame
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix Submodule Algebra
open scoped Polynomial Matrix BigOperators
variable {k E J:Type} [Field k] [Field E] [Fintype J]
local notation "F" => FractionRing (Polynomial k)
variable [Algebra (FractionRing (Polynomial k)) E] [Algebra k E] [IsScalarTower k (FractionRing (Polynomial k)) E]
local notation "ι" => algebraMap (Polynomial k) F
theorem function_frame (v:J→E) (li:LinearIndependent k v) :
    ∃ r:ℕ, r=finrank F (span F (Set.range v)) ∧
      ∃ (w:Fin r→E) (Q:Matrix (Fin r) J (Polynomial k)) (T:Matrix J (Fin r) (Polynomial k)) (pick:Fin r↪J),
        LinearIndependent F w ∧
        (∀j,v j=∑i,ι (Q i j) • w i) ∧ (∀i,w i=∑j,ι (T j i) • v j) ∧
        (Q.submatrix _root_.id pick).det≠0 ∧ Fintype.card J≤r+(Q.submatrix _root_.id pick).det.natDegree := by
  classical
  obtain ⟨I,σ,inj,sp,ind⟩:=exists_linearIndependent' F v
  letI : Finite I:=Finite.of_injective σ inj
  letI : Fintype I:=Fintype.ofFinite I
  let r:=Fintype.card I
  let e:Fin r≃I:=(Fintype.equivFin I).symm
  let sel:Fin r↪J:=e.toEmbedding.trans ⟨σ,inj⟩
  have il:LinearIndependent F (fun i=>v (sel i)):=ind.comp e e.injective
  let U:=span F (Set.range (fun i=>v (sel i)))
  have same : U=span F (Set.range v) := by
    rw [←sp];exact congrArg (span F) (e.surjective.range_comp (v ∘ σ))
  let b : Basis (Fin r) F U:=Basis.span il
  let f (j:J):U:=⟨v j,same ▸ subset_span ⟨j,rfl⟩⟩
  let M:Matrix (Fin r) J F:=fun i j=>b.equivFun (f j) i
  let synth:(Fin r→F)→ₗ[F]E:=U.subtype.comp b.equivFun.symm.toLinearMap
  have evaluation (j:J):synth (M.col j)=v j := by
    change ((b.equivFun.symm (b.equivFun (f j)):U):E)=_
    rw [LinearEquiv.symm_apply_apply]
  have base : M.submatrix _root_.id sel=1 := by
    ext i j
    change b.repr (f (sel j)) i=_
    have ej : f (sel j)=b j := Subtype.ext (Basis.coe_span_apply il j).symm
    rw [ej,b.repr_self,Matrix.one_apply,Finsupp.single_apply]
    simp only [eq_comm]
  have liM : LinearIndependent k M.col :=
    LinearIndependent.of_comp (synth.restrictScalars k) (show LinearIndependent k (synth∘M.col) from
      (show synth∘M.col=v from funext evaluation).symm ▸ li)
  obtain ⟨Q,T,B,pick,_,rep,back,nz,sz⟩ := primitive_minor M ⟨sel,by rw [base,Matrix.det_one];exact one_ne_zero⟩ liM
  have detB:B.det≠0 := by
    have eq:1 = B.det*((Q.map ι).submatrix _root_.id sel).det := by
      have h:=congrArg Matrix.det base.symm
      rw [rep,Matrix.submatrix_mul _ _ _root_.id _root_.id sel Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul,Matrix.det_one] at h
      exact h
    exact fun h=>one_ne_zero (eq.trans (by rw [h,zero_mul]))
  let w (j:Fin r):E:=synth (B.col j)
  have sx:Function.Injective synth:=Subtype.val_injective.comp b.equivFun.symm.injective
  have ilB:LinearIndependent F B.col:=Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr detB))
  have sin {A D C:Type} [Fintype D] (N:Matrix A D F) (U':Matrix D C F) (j:C) :
      (N*U').col j=∑l:D,U' l j • N.col l := by
    ext i;rw [Finset.sum_apply];simp only [Matrix.col_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨r,?_,w,Q,T,pick,ilB.map' synth (LinearMap.ker_eq_bot_of_injective sx),?_,?_,nz,?_⟩
  · rw [←same,finrank_eq_card_basis b,Fintype.card_fin]
  · intro j
    calc v j=synth (M.col j):=(evaluation j).symm
         _ = _ := by rw [rep,sin,map_sum];simp only [map_smul,Matrix.map_apply,w]
  · intro i
    change synth (B.col i)=_
    rw [back,sin,map_sum];simp only [map_smul,Matrix.map_apply,evaluation]
  · simpa only [Fintype.card_fin] using sz
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedFamilyFrame
section Merged_R6960MarkedNativeNorm
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (Scalar ChartField)
open MonicFourChartDescent RetainedRestrictionTorus RetainedSurfaceClass CollisionMarked Polynomial Matrix Algebra Finset Module Submodule
open scoped Polynomial Matrix BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority:=2200) : SMul (Polynomial Scalar) ChartField := (inferInstance:Algebra (Polynomial Scalar) ChartField).toSMul
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "j" => algebraMap (Polynomial Scalar) ChartField
local notation "aE" => algebraMap ChartField E
def planeFinite : NormalizedFiber.Plane L→+*ChartField :=
  (baseChart (reference true false)).subtype.comp (oriented true false).toRingHom
local notation "πp" => planeFinite
local instance (priority:=2300) : Algebra Scalar ChartField :=
  RatFunc.instAlgebraOfPolynomial Scalar Scalar
scoped instance scalarFieldAlgebra (E:Type) [Field E] [Algebra ChartField E] : Algebra Scalar E :=
  ((algebraMap ChartField E).comp RatFunc.C).toAlgebra
scoped instance scalarFieldTower (E:Type) [Field E] [Algebra ChartField E] : IsScalarTower Scalar ChartField E :=
  IsScalarTower.of_algebraMap_eq (fun r=>rfl)
scoped instance constantScalarTower (E:Type) [Field E] [Algebra ChartField E] : IsScalarTower L Scalar E :=
  IsScalarTower.of_algebraMap_eq (fun r=>rfl)
theorem native_norm {J:Type} [Fintype J] (v:J→E) (li:LinearIndependent L v)
    (i:ℕ) (T:Finset L) (nz:∀z∈T,z≠0) (o:Tor E) (word:L→Tor E)
    (cols:∀h,Column i T o word (v h)) (b:PowerBasis ChartField E) (simple:(minpoly ChartField b.gen).Separable)
    (a:ChartField) (an:a≠0) (ord:(o:E)=aE a*b.gen)
    (q:(Polynomial (NormalizedFiber.Plane L))) (root:q.eval₂ ((algebraMap ChartField E).comp πp) (o:E)=0)
    (sep:∀z∈T,(q.map (genericFibreBase z)).Separable)
    (baseWord:∀z∈T,∃w:ChartField,(word z:E)=aE w) :
    ∃ (r d:ℕ),r=finrank Scalar (span Scalar (Set.range v)) ∧ Fintype.card J≤r+d ∧ b.dim*d≤T.card*r := by
  classical
  have : FiniteDimensional ChartField E:=b.finite
  obtain ⟨r,rank,w,Q,T₀,pick,wli,exp,back,nq,m⟩:=function_frame v li
  obtain ⟨p,ps,c,ev,horizontal,det⟩:=horizontal_frame_over (k:=L) swapBase b simple w wli
  let Ω:=p.SplittingField
  let δ:=algebraMap ChartField Ω
  letI : IsGalois ChartField Ω := IsGalois.of_separable_splitting_field (p:=p) ps
  let jeg:=algebraMap (Polynomial Scalar) Ω
  have extb (n:Fin r) (a:ChartField) : ev n (aE a)=δ (rowBase (c n) a) := horizontal n a
  have cof (n:Fin r) (z:(Polynomial L)) : ev n (algebraMap Scalar E (algebraMap (Polynomial L) Scalar z))=jeg (z.map inner) := by
    change ev n (aE (RatFunc.C _))=_
    rw [extb,row_seed_polynomial];exact (IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω _).symm
  let A:Matrix (Fin r) J Ω:=fun n t=>ev n (v t)
  let B:Matrix (Fin r) (Fin r) Ω:=fun n t=>ev n (w t)
  let inc:=jeg.comp (Polynomial.mapRingHom inner)
  have eqA:A=B*Q.map inc := by
    ext n t;change ev n (v t)=_
    rw [exp,map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl;intro h _
    rw [Algebra.smul_def,map_mul,cof,mul_comm];rfl
  have eqB:B=A*T₀.map inc := by
    ext n t;change ev n (w t)=_
    rw [back,map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl;intro h _
    rw [Algebra.smul_def,map_mul,cof,mul_comm];rfl
  let labels:=T.image inner
  let place (z:Scalar):=markPlace Scalar Ω z
  let qs (n:Fin r):=q.map (rowPlane (c n))
  have localRoot (n:Fin r) : (qs n).eval₂ jeg (ev n (o:E))=0 := by
    have mapcoef:jeg.comp (rowPlane (c n))=(ev n).comp ((algebraMap ChartField E).comp πp) :=
      RingHom.ext (fun a=>(IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω _).trans
        ((congrArg δ (row_plane (c n) a)).symm.trans (extb n _).symm))
    rw [show qs n=q.map (rowPlane (c n)) from rfl,eval₂_map,mapcoef,←Polynomial.hom_eval₂,root,map_zero]
  have deg (n:Fin r) : (minpoly ChartField (ev n (o:E))).natDegree=b.dim := by
    rw [ord];exact scaled_row_degree b (rowBase (c n)) (ev n) (extb n) a an
  have records (z:Scalar) (hz:z∈labels) :
      ∃ (A':SheetNorm.Aut Scalar Ω→Matrix (Fin r) J (place z).V) (rows:SheetNorm.Aut Scalar Ω→Finset (Fin r)),
      (∀g n h,(A' g n h:Ω)=g (jeg (polePolynomial labels)*A n h)) ∧
      (∀g,∀n∈rows g,∀h,(place z).pi∣A' g n h) ∧
      b.dim*(∑g,(rows g).card)=Fintype.card (SheetNorm.Aut Scalar Ω)*((b.dim-1)*Fintype.card (Fin r)) := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨wx,wordValue⟩:=baseWord x hx
    apply actual_place_rows T i b.dim v o word cols c ev extb deg qs localRoot x hx
      ((map_ne_zero_iff _ inner.injective).mpr (nz x hx)) (place (inner x))
    · intro n
      change ((q.map (rowPlane (c n))).map _).Separable
      rw [Polynomial.map_map,row_specialization,←Polynomial.map_map]
      exact (sep x hx).map
    · intro g n;rw [wordValue,extb,g.commutes]
  choose A' row fetch off freq using records
  let locals (z:Scalar) := if hz:z∈labels then A' z hz else 0
  let rows (z:Scalar) := if hz:z∈labels then row z hz else fun _=>∅
  have cost:=count_from_original_columns inner labels Q T₀ pick nq A B det eqA eqB
    (fun n h=>mapped_finite (c n) (ev n) (extb n) (cols h).1)
    (fun n h=>mapped_infty (c n) (ev n) (extb n) (cols h).1) b.dim (by
      have :=Module.finrank_pos (R:=ChartField) (M:=E); rwa [b.finrank] at this)
    (fun z=>(place z).V) (fun z=>(place z).lift) (fun z=>(place z).V.subtype)
    (fun _=>Subtype.val_injective) (fun z=>RingHom.ext (place z).value) (fun z=>(place z).pi)
    (fun z _=>⟨(place z).pi_ne,(place z).pi_residue,rfl⟩) locals rows
    (fun z hz g n h=>by rw [show locals z=A' z hz from dif_pos hz];exact fetch z hz g n h)
    (fun z hz=>by simpa only [locals,rows,dif_pos hz] using off z hz)
    (fun z hz=>by simpa only [rows,dif_pos hz] using freq z hz)
  exact ⟨r,_,rank,m,by simpa only [labels,card_image_of_injective _ inner.injective,Fintype.card_fin] using cost⟩
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedNativeNorm
end ZMerged_R6960MarkedNativeNorm
end
end UnitLegacyPart237

section UnitLegacyPart238
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra
open RetainedRestrictionTorus MarkedEvaluation
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E]
local instance multiplesAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
def chartSubring (b:Bool) (z:L) : Subring (Axis E true z) where
  carrier := chartImage E true z b
  zero_mem' := (chartImage E true z b).zero_mem
  one_mem' := ⟨1,isIntegral_one,map_one (Ideal.Quotient.mk (axisIdeal E true z))⟩
  add_mem' := (chartImage E true z b).add_mem
  mul_mem' := by
    rintro _ _ ⟨u,iu,rfl⟩ ⟨v,iv,rfl⟩
    exact ⟨u*v,iu.mul iv,map_mul (Ideal.Quotient.mk (axisIdeal E true z)) _ _⟩
  neg_mem' := (chartImage E true z b).neg_mem
theorem chart_poly_mem [FiniteDimensional ChartField E] (b:Bool) (z:L) (nz:z≠0) (h:(Polynomial L)) :
    polyMap E true z b h∈chartImage E true z b := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let e := axisFibreData (E:=E) b z nz
  refine (e.property.2.2 _).mp ⟨baseMap E z h,?_⟩
  exact axisFibreData_scalar b z nz h
theorem marked_axis_multiple [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (z:L) (nz:z≠0) (η:AxisGeneric (E:=E) z)
    (h d : (Polynomial L)) (a:ℕ) (degree:h.natDegree≤a) (unit:d.eval 0≠0)
    (finite : ∃ v∈chartImage E true z false,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η)
    (infinity : ∃ v∈chartImage E true z true,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z true d)*η) :
    ∃ v:Axis E true z,FibreSection (E:=E) a z v ∧
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η := by
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let Af := chartSubring (E:=E) false z
  let Ai := chartSubring (E:=E) true z
  let ρ := axisToGeneric (E:=E) z
  let ι := ρ.comp (algebraMap L U)
  let xu : Vˣ := Units.map ρ.toMonoidHom (axisX (E:=E) z)
  let φf : Af→+*V := ρ.comp Af.subtype
  let φi : Ai→+*V := ρ.comp Ai.subtype
  let poly := (polyMap E true z true).codRestrict Ai (fun h=>chart_poly_mem true z nz h)
  let : Algebra (Polynomial L) Ai := poly.toAlgebra
  have ev (b:Bool) (p:(Polynomial L)) :
      ρ (polyMap E true z b p)=p.eval₂ ι (if b then (↑xu⁻¹:V) else ↑xu) := by
    rw [axis_polyEval,Polynomial.hom_eval₂]
    cases b <;> rfl
  have scal (p:(Polynomial L)) : φi (algebraMap (Polynomial L) Ai p)=p.eval₂ ι (↑xu⁻¹) := ev true p
  have common (u:Af) : ∃ n:ℕ,∃ v:Ai,φi v=(↑xu⁻¹:V)^n*φf u := by
    let S := Submonoid.powers (Polynomial.X:(Polynomial L))
    let : Module (Polynomial L) U := Module.compHom U (chartEmbedding (k:=L) true).toRingHom
    let nmap := nativeMap E true z true
    let : IsLocalizedModule S nmap := native_localization E true z nz true
    obtain ⟨⟨v,p⟩,rel⟩ := IsLocalizedModule.surj S nmap (u:U)
    obtain ⟨n,pn⟩ := p.property
    let y : Ai := ⟨v.val,v.property⟩
    refine ⟨n,y,?_⟩
    change axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))*(u:U)=v.val at rel
    have axisPow : axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=((↑(axisX (E:=E) z)⁻¹:U)^n) := by
      rw [show axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=polyMap E true z true p from
        DFunLike.congr_fun (signed_chart E true z true) _]
      rw [←pn,map_pow,axis_polyEval]
      exact congrArg (·^n) (eval₂_X _ _)
    rw [axisPow] at rel
    have mapped := congrArg ρ rel
    rw [map_mul,map_pow] at mapped
    exact mapped.symm
  obtain ⟨vf,vfm,vfeq⟩ := finite
  obtain ⟨vi,vim,vieq⟩ := infinity
  have fin : ∃ u:Af,φf u=h.eval₂ ι (xu:V)*η :=
    ⟨⟨vf,vfm⟩,vfeq.trans (congrArg (·*η) (ev false h))⟩
  have inf : ∃ u:Ai,φi u=d.eval₂ ι (↑xu⁻¹)*η :=
    ⟨⟨vi,vim⟩,vieq.trans (congrArg (·*η) (ev true d))⟩
  obtain ⟨u,v,ueq,veq⟩ := marked_multiple_two_charts ι xu φf φi scal common η d unit inf h a degree fin
  have target : (v:U)=((↑(axisX (E:=E) z)⁻¹:U)^a)*(u:U) := by
    apply axisToGeneric_injective z nz
    rw [map_mul,map_pow]
    exact veq
  have umf : (u:U)∈chartImage E true z false := u.property
  have vmi : (v:U)∈chartImage E true z true := v.property
  exact ⟨(u:U),fibreSection_of_chart_pair (E:=E) a z (u:U) umf (target ▸ vmi),
    ueq.trans (congrArg (·*η) (ev false h).symm)⟩
end
end Lower6960.CollisionMarked
end

section
section Merged_R6960CollisionMarkedAxisWord
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra Module
open RetainedRestrictionTorus
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E]
local instance wordAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance wordFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
private def relocatedPowerBasis (b:PowerBasis ChartField E) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
    PowerBasis (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let m := axisFractionBasis (E:=E) false b.basis
  exact { gen := b.gen, dim := b.dim, basis := m.val
          basis_eq_pow := fun i=>(m.property i).trans (b.basis_eq_pow i) }
def axisScaledOrdinate (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (g:E)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval g (projectedRaw P)=0) : Tor E := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  exact intoTorus E (reference true false)
    (axisPlaneOrder false (scaledRoot (projectedRaw P) g pn root))
def axisScaledWord (P:CurvatureSquares.Ordinate) (z:L) (S:(Polynomial L)) : Tor E :=
  along E true false ((projectedRaw P).leadingCoeff.eval (C z)*S)
theorem actual_axis_projector [FiniteDimensional ChartField E] (p:ℕ)
    [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) :
    ∃ η:AxisGeneric (E:=E) z, IsReduced (AxisGeneric (E:=E) z) ∧ η^2=η ∧ η≠0 ∧
      axisToGeneric (E:=E) z (red E true z
        (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0 := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  let c := relocatedPowerBasis b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis c.basis
  let G := axisGenericData (E:=E) false z nz
  let q := (projectedRaw P).integralNormalization.map (genericFibreBase z)
  let g := G.val
  obtain ⟨e,H,_,sep,_,_,_,_,idem,nonzero,_,kills⟩ :=
    projected_word_sheet p P large small c dim root z S mark
  let η := g (e (AdjoinRoot.mk q H))
  have r : IsReduced (AdjoinRoot q) := separable_adjoinRoot_reduced q sep
  let f := g.symm.trans e.toRingEquiv.symm
  have redV : IsReduced (AxisGeneric (E:=E) z) := by
    constructor
    intro x hx
    apply f.injective
    rw [map_zero]
    exact r.eq_zero _ (hx.map f.toRingHom)
  refine ⟨η,redV,?_,fun h=>nonzero (g.map_eq_zero_iff.mp h),?_⟩
  · exact (map_pow g _ 2).symm.trans (congrArg g idem)
  let y := (projectedRaw P).leadingCoeff.eval (C z)*S
  let U := Axis E true z
  let V := FibreGeneric (E:=E) z
  let K := FractionRing (Polynomial L)
  let a := scaledRoot (projectedRaw P) b.gen pn root
  let φ := axisFibreData (E:=E) false z nz
  have wordVal : genericFibreBase z (projectedRaw P).leadingCoeff*RetainedCompression.incl S=
      algebraMap (Polynomial L) K y := by
    rw [map_mul]
    rfl
  have kills' : ((1 ⊗ₜ[(Polynomial L)] quotientMap E z a : V)-algebraMap (Polynomial L) V y)*
      e (AdjoinRoot.mk q H)=0 := by
    rw [wordVal] at kills
    exact kills
  have mapped := congrArg g kills'
  rw [map_mul,map_sub,map_zero,G.property.1,axisGenericData_scalar,φ.property.2.1] at mapped
  change (axisToGeneric (E:=E) z (red E true z (axisScaledOrdinate P pn b.gen root))-
    axisToGeneric (E:=E) z (red E true z (axisScaledWord P z S)))*η=0 at mapped
  change axisToGeneric (E:=E) z (Ideal.Quotient.mk (axisIdeal E true z)
    (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0
  rw [map_sub,map_sub]
  exact mapped
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisWord
section Merged_R6960CollisionMarkedAxisFamily
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus MarkedEvaluation Polynomial
open CollisionTame Finset Module
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
open Lower6960.CollisionMarked (chart_poly_mem chartSubring)
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance familyAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
theorem actual_axis_marked_family (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) (s:ℕ)
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf})
    (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    [DecidableEq L]
    (gi:(Bivariate.swap δi).trailingCoeff.eval z≠0) :
    (branchProduct (Bivariate.swap δf)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial L), d≠0 ∧ d^2∣δf.eval (C z) ∧
      (∀ x∈d.roots,2≤((branchProduct (Bivariate.swap δf)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∃ v:Fin (s+1-d.natDegree)→Axis E true z,
        LinearIndependent L v ∧
        (∀i,FibreSection (E:=E) s z (v i)) ∧
        ∀i,red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S)*v i=0 := by
  classical
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let ρ := axisToGeneric (E:=E) z
  obtain ⟨η,reduced,idem,nonzero,kills⟩ := actual_axis_projector p P pn large small b dim root z nz S mark
  let : IsReduced V := reduced
  have size : finrank ChartField E<p := by rw [b.finrank,dim]; exact small
  obtain ⟨gf,d,dn,dsquare,dsupport,clearF⟩ := actual_axis_finite_index (E:=E) p size z nz δf nf df
  obtain ⟨D,d0,clearI⟩ := actual_axis_infinity_index (E:=E) p size z nz δi ni di gi
  let J := Fin (s+1-d.natDegree)
  let h (i:J) : (Polynomial L) := d*Polynomial.X^i.val
  have degree (i:J) : (h i).natDegree≤s := by
    unfold h
    rw [natDegree_mul dn (pow_ne_zero _ Polynomial.X_ne_zero),natDegree_X_pow]
    have lt := i.isLt
    change i.val<s+1-d.natDegree at lt
    omega
  obtain ⟨a,am,ae⟩ := clearF η idem
  have clear_prod (i:J) : ∃ v∈chartImage E true z false,
      ρ v=ρ (polyMap E true z false (h i))*η := by
    let c := polyMap E true z false (Polynomial.X^i.val)
    refine ⟨c*a,(Lower6960.CollisionMarked.chartSubring (E:=E) false z).mul_mem
      (Lower6960.CollisionMarked.chart_poly_mem false z nz _) am,?_⟩
    rw [map_mul,ae]
    change ρ (polyMap E true z false (Polynomial.X^i.val))*_=
      ρ (polyMap E true z false (d*Polynomial.X^i.val))*η
    rw [map_mul,map_mul]
    ring
  choose v vreg vvalue using fun i:J=>marked_axis_multiple z nz η (h i) D s (degree i) d0
    (clear_prod i) (clearI η idem)
  refine ⟨gf,d,dn,dsquare,dsupport,v,?_,vreg,?_⟩
  · have units_poly (w:(Polynomial L)) (wne:w≠0) : IsUnit (ρ (polyMap E true z false w)) := by
      let : Algebra (Plane L) E := axisPlaneAlgebra false
      let R := (Polynomial L)
      let K := FractionRing R
      let W := FibreGeneric (E:=E) z
      let e := (axisGenericData (E:=E) false z nz).val
      rw [←axisGenericData_scalar (E:=E) false z nz w]
      have wu := IsUnit.mk0 (algebraMap R K w) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr wne)
      change IsUnit (e (algebraMap R W w))
      rw [IsScalarTower.algebraMap_apply R K W]
      let jW : K→+*W := Algebra.TensorProduct.includeLeftRingHom (R:=R) (A:=K) (B:=Fiber E z)
      have out : IsUnit ((e.toRingHom.comp jW) (algebraMap R K w)) := RingHom.isUnit_map (e.toRingHom.comp jW) wu
      exact out
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    let H : (Polynomial L) := ∑ j:J,Polynomial.monomial j.val (c j)
    let f : (Polynomial L)→+*V := ρ.comp (polyMap E true z false)
    have HC (q:L) : f (C q)=ρ (algebraMap L U q) := by
      change ρ (polyMap E true z false (C q))=_
      rw [axis_polyEval,eval₂_C]
    have eq : f (d*H)*η=0 := by
      have mapped := congrArg ρ zero
      rw [map_sum,map_zero] at mapped
      unfold H
      rw [mul_sum,map_sum,Finset.sum_mul]
      apply Eq.trans _ mapped
      apply Finset.sum_congr rfl
      intro j _
      rw [←C_mul_X_pow_eq_monomial]
      have changePoly : d*(C (c j)*Polynomial.X^j.val)=C (c j)*h j := by dsimp [h]; ring
      rw [changePoly,map_mul,HC]
      change ρ (algebraMap L U (c j))*ρ (polyMap E true z false (h j))*η =
        ρ (algebraMap L U (c j)*v j)
      rw [map_mul ρ,show ρ (v j)=ρ (polyMap E true z false (h j))*η from vvalue j]
      ring
    have Hzero : H=0 := by
      by_contra Hn
      have u : IsUnit (f (d*H)) := units_poly _ (mul_ne_zero dn Hn)
      obtain ⟨u,hu⟩ := u
      have k := congrArg (fun x:V=>(↑u⁻¹:V)*x) eq
      rw [mul_zero,←mul_assoc,←hu,Units.inv_mul,one_mul] at k
      exact nonzero k
    have c0 := congrArg (fun f:(Polynomial L)=>f.coeff i.val) Hzero
    simp only [H,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff,coeff_zero] at c0
    have val : (∑ j:J, if j=i then c j else 0)=c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne; simp [ne]
      · simp
    exact val.symm.trans c0
  · intro i
    apply axisToGeneric_injective z nz
    rw [map_mul,map_zero,vvalue]
    calc _ = (ρ (red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η)*
          ρ (polyMap E true z false (h i)) := by ring
         _ = _ := by rw [kills,zero_mul]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisFamily
end

section
section Merged_R6960CollisionMarkedGlobalSum
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial LaurentPolynomial CollisionTame Finset
open scoped Polynomial BigOperators
private theorem overlap_degree_one {R:Type} [CommRing R] [IsDomain R]
    (δf δi:(Polynomial R)) (nf:δf≠0) (c:R) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C c*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m := by
  let n : ℤ := δf.natDegree
  have left : δf.toLaurent.coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nf,rfl⟩)
  by_contra! bad
  change m<n at bad
  have right : δi.toLaurent.coeff (-(n-m))=0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [support_coeff_toLaurent]
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (j:ℤ)=-(n-m) at hj
    omega
  have eq := congrArg (fun f:LaurentPolynomial R=>f.coeff n) overlap
  rw [←single_eq_C_mul_T,AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n-m) (by intro v _; omega),
    invert_apply,right,mul_zero] at eq
  exact left eq
theorem plane_overlap_degree_caps {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m ∧ (δi.natDegree:ℤ)≤m := by
  refine ⟨overlap_degree_one δf δi nf (C c) m overlap,?_⟩
  have ni : δi≠0 := by
    rintro rfl
    apply nf
    exact Polynomial.toLaurent_injective (by simpa only [map_zero,mul_zero] using overlap)
  have moved := congrArg (invert (R:=(Polynomial k))) overlap
  rw [map_mul,map_mul,invert_C,invert_T,involutive_invert] at moved
  have mirror : δi.toLaurent=LaurentPolynomial.C (Polynomial.C c⁻¹)*T m*invert δf.toLaurent := by
    rw [moved]
    calc _ = (LaurentPolynomial.C (Polynomial.C c⁻¹) * LaurentPolynomial.C (Polynomial.C c)) *
              (T m * T (-m)) * δi.toLaurent := by
                 rw [←map_mul,←map_mul,inv_mul_cancel₀ cn,map_one,map_one,←T_add,add_neg_cancel,T_zero,one_mul,one_mul]
         _ = _ := by ring
  exact overlap_degree_one δi δf ni (C c⁻¹) m mirror
theorem plane_degree_from_line_transition {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent)
    (z:k) (good:δf.map (evalRingHom z)≠0)
    (df di:(Polynomial k)) (af:Associated df (δf.map (evalRingHom z))) (ai:Associated di (δi.map (evalRingHom z)))
    (G:LaurentPolynomial k) (unit:IsUnit G) (trace:invert di.toLaurent=G^2*df.toLaurent)
    (s:ℕ) (measure:G.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    δf.natDegree≤2*s ∧ δi.natDegree≤2*s := by
  obtain ⟨d,gdeg,exponent⟩ := overlap_transition_exponent δf δi c cn m overlap
    (evalRingHom z) good df di af ai G unit trace
  have d_eq := WithBot.coe_injective (gdeg.symm.trans measure)
  obtain ⟨f,i⟩ := plane_overlap_degree_caps δf δi nf c cn m overlap
  omega
theorem native_index_sum {k:Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p:ℕ) [CharP (FractionRing (Polynomial k)) p]
    (δ:(Polynomial (Polynomial k))) (nz:δ≠0) (s t:ℕ)
    (xc:CurvatureSquares.height δ≤2*s) (zc:δ.natDegree≤2*t) (tame:2*s<p)
    (U:Finset k) (idx:k→(Polynomial k))
    (good:∀z∈U,(branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (support:∀z∈U,∀x∈(idx z).roots,
      2≤((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x)
    (square:∀ z∈U,(idx z)^2∣δ.eval (Polynomial.C z)) :
    (∑ z∈U,(idx z).natDegree)≤8*s*t := by
  let D := Bivariate.swap δ
  have nD : D≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have xD : D.natDegree≤2*s := xc
  have zD : CurvatureSquares.height D≤2*t := by
    change (Bivariate.swap (Bivariate.swap δ)).natDegree≤2*t
    rwa [Bivariate.swap_swap_apply]
  have small : (branchProduct D).natDegree<p :=
    (natDegree_le_of_dvd (branch_dvd D nD) nD).trans_lt (xD.trans_lt tame)
  have sep := BranchCollisions.tame_separable p (branch_squarefree D) small
  apply branch_index_of_discriminant D nD sep U good idx support ?_ xD zD
  intro z hz
  have eq : δ.eval (Polynomial.C z)=D.map (evalRingHom z) := by
    simpa only [D,Bivariate.swap_swap_apply] using RetainedCompression.eval_swap D z
  exact eq ▸ square z hz
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGlobalSum
section Merged_R6960MarkedActualCount
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open CollisionMarked NormalizedFiber RetainedRestrictionTorus RetainedSurfaceClass
open RetainedTwistedRestriction Polynomial Finset Algebra Module Submodule
open scoped Polynomial BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (finite_along)
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
local notation "aE" => algebraMap ChartField E
theorem actual_good_count (p:ℕ) [CharP L p] [CharP Scalar p] [DecidableEq L]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (lo:2≤P.natDegree) (hi:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root:let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (s t:ℕ) (positive:0<s) (tame:2*s<p) (surface:Budget E (s-1) (s+s*t))
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf}) (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    (xc:CurvatureSquares.height δf≤2*s) (zc:δf.natDegree≤2*t)
    (U:Finset L) (nz:∀z∈U,z≠0) (words:L → Polynomial L) (mark:∀z∈U,RetainedCompression.MarkedFiber P z (words z))
    (boundary:∀z∈U,(Bivariate.swap δi).trailingCoeff.eval z≠0)
    (vertical:∀(m:ℕ)(v:Fin m→E),(∀j,controlled E (s-1) U (v j))→
      finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s) :
    U.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1) := by
  classical
  let ord:=axisScaledOrdinate P pn b.gen root
  let word (z:L):Tor E:=axisScaledWord P z (words z)
  have one (z:U):=(actual_axis_marked_family (E:=E) p P pn lo hi b dim root z.val (nz _ z.property) (words z)
    (mark _ z.property) (s-1) δf δi nf ni df di (boundary _ z.property))
  choose good d dn square support v indep reg kills using one
  let index (z:L):(Polynomial L):=if hz:z∈U then d ⟨z,hz⟩ else 1
  have sum:=native_index_sum p δf nf s t xc zc tame U index (fun z hz=>good ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact support ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact square ⟨z,hz⟩)
  let J (z:U):=Fin (s-1+1-(d z).natDegree)
  obtain ⟨m,f,li,columns,lifts⟩:=family_from_fibres (E:=E) (s-1) (s+s*t) surface U nz J v reg indep ord word kills
  let raw:=projectedRaw P
  let a:=planeFinite raw.leadingCoeff
  have scale : (ord:E)=aE a*b.gen := rfl
  have aa : Function.Injective planeFinite:=Subtype.val_injective.comp (oriented true false).injective
  have an : a≠0 := (map_ne_zero_iff _ aa).mpr (leadingCoeff_ne_zero.mpr pn)
  have rr : raw.eval₂ ((algebraMap ChartField E).comp planeFinite) b.gen=0 := root
  have scaledRoot : raw.integralNormalization.eval₂ ((algebraMap ChartField E).comp planeFinite) (ord:E)=0 := by
    let j:Plane L→+*E:=(algebraMap ChartField E).comp planeFinite
    letI := j.toAlgebra
    exact integralNormalization_aeval_eq_zero (z:=b.gen) (show aeval b.gen raw=0 from rr)
      (fun a h=>((algebraMap ChartField E).injective.comp aa) (h.trans (map_zero j).symm))
  have wordBase (z:L) (_:z∈U):∃w:ChartField,(word z:E)=aE w := by
    let w:=raw.leadingCoeff.eval (C z)*words z
    refine ⟨planeFinite (C w),?_⟩
    have eq:=Lower6960.RetainedSurfaceClass.finite_along E true false w
    exact congrArg (fun v:Tor E=>(v:E)) eq.symm
  obtain ⟨r,poles,rank,dimBound,orbit⟩:=native_norm f li (s-1) U nz ord word columns b
    (Algebra.IsSeparable.isSeparable ChartField b.gen) a an scale raw.integralNormalization scaledRoot
    (fun z hz=>normalized_fibre_separable z P _ p (by omega) hi (mark z hz)) wordBase
  have rle := vertical m f (fun j=>(columns j).1)
  rw [←rank] at rle
  let loss:=∑z∈U,(index z).natDegree
  have localSize :
      U.card*s≤loss+∑z:U,Fintype.card (J z) := by
    rw [show U.card*s=∑z:U,s from (by simp)]
    have together := Finset.sum_le_sum (s:=Finset.univ) (fun (z:U) _=>
      show s≤(index z.val).natDegree+Fintype.card (J z) from by
        rw [show index z.val=d z from dif_pos z.property]
        change s≤(d z).natDegree+Fintype.card (Fin (s-1+1-(d z).natDegree))
        rw [Fintype.card_fin];omega)
    rw [Finset.sum_add_distrib] at together
    have matched : ∑ z:U,(index z.val).natDegree=loss := by
      change ∑ z∈U.attach,(index z.val).natDegree=_
      exact Finset.sum_attach U (fun a=>(index a).natDegree)
    rwa [matched] at together
  rw [dim] at orbit
  rw [Fintype.card_fin] at dimBound
  apply price (loss:=loss) (obstructions:=s+s*t) (ordinary:=s) (meromorphic:=m) (rank:=r) (pole:=poles)
    positive (by omega) rle sum le_rfl le_rfl _ dimBound orbit
  omega
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedActualCount
end
end UnitLegacyPart238

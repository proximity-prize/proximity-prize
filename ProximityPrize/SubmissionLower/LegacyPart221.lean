-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart220
import Mathlib.Data.Nat.Basic
import ArkLib.Data.Polynomial.FractionFieldResultant
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_KoalaRectAxes
namespace KoalaRectAxes
open KoalaRect (area rectDebit rectGain rectSlots)
open K1_14 (Shape)
def swap (u : Fin 2 → ℕ) : Fin 2 → ℕ := ![u 1, u 0]
@[simp] theorem swap_zero (u : Fin 2 → ℕ) : swap u 0 = u 1 := rfl
@[simp] theorem swap_one (u : Fin 2 → ℕ) : swap u 1 = u 0 := rfl
theorem slots_swap (u d : Fin 2 → ℕ) (r : ℕ) :
    rectSlots (swap u) (swap d) r = rectSlots u d r := by
  simp only [rectSlots, swap_zero, swap_one]
  exact Nat.mul_comm _ _
theorem debit_swap (h nodes moment : ℕ) (u : Fin 2 → ℕ) :
    rectDebit h nodes moment (swap u) = rectDebit h nodes moment u := by
  simp only [rectDebit, area, swap_zero, swap_one]
  ring
theorem gain_swap (A h : ℕ) (s : Shape) (E : ℕ) (u d : Fin 2 → ℕ) :
    rectGain A h s E (swap u) (swap d) = rectGain A h s E u d := by
  simp only [rectGain, slots_swap]
end KoalaRectAxes
end Merged_KoalaRectAxes
end

section
section Merged_R6960BranchCollisions
noncomputable section
set_option maxHeartbeats 1200000
namespace Lower6960.BranchCollisions
open Polynomial Finset
open ProximityPrize.SubmissionLower.MatrixRootMultiplicity
open CurvatureSquares (mulBox)
open scoped Polynomial BigOperators
variable {K : Type} [Field K] [DecidableEq K]
omit [DecidableEq K] in
theorem divisor_corank {f g d : (Polynomial K)} {m n : ℕ}
    (hf : f≠0) (df : d∣f) (dg : d∣g) (fm : f.natDegree≤m) (gn : g.natDegree≤n) :
    d.natDegree≤m+n-(sylvester f g m n).rank := by
  obtain ⟨a,fa⟩ := df
  obtain ⟨b,gb⟩ := dg
  have prod : d*a≠0 := fa ▸ hf
  have dn := left_ne_zero_of_mul prod
  have an := right_ne_zero_of_mul prod
  have afit : a.natDegree+d.natDegree≤m := by
    rw [Nat.add_comm,←natDegree_mul dn an,←fa]; exact fm
  let U := mulBox (L:=K) a d.natDegree m (fun _=>afit)
  have bfit (hb : (-b)≠0) : (-b).natDegree+d.natDegree≤n := by
    have bn : b≠0 := fun hz=>hb (by simp [hz])
    rw [gb,natDegree_mul dn bn] at gn
    rw [natDegree_neg]; omega
  let V := mulBox (L:=K) (-b) d.natDegree n bfit
  let S := sylvesterMap f g fm gn
  let B := U.prod V
  have ker (u : degreeLT K d.natDegree) : B u∈LinearMap.ker S := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f*(-b*(u:(Polynomial K)))+g*(a*(u:(Polynomial K)))=0
    rw [fa,gb]; ring
  let L := B.codRestrict (LinearMap.ker S) ker
  have inj : Function.Injective L := by
    intro x y eq
    apply Subtype.ext
    exact mul_left_cancel₀ an (congrArg (fun v : LinearMap.ker S=>(v.val.1 : (Polynomial K))) eq)
  let := Module.Finite.of_basis (degreeLT.basis K m)
  let := Module.Finite.of_basis (degreeLT.basis K n)
  have h := LinearMap.finrank_le_finrank_of_injective (f:=L) inj
  have dim (t : ℕ) : Module.finrank K (degreeLT K t)=t := by
    simpa using Module.finrank_eq_card_basis (degreeLT.basis K t)
  rw [dim] at h
  have rank := S.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,dim,dim] at rank
  have eq : (sylvester f g m n).rank=Module.finrank K (LinearMap.range S) := by
    let dom := ((degreeLT.basis K m).prod (degreeLT.basis K n)).reindex finSumFinEquiv
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _) dom,
      ←toMatrix_sylvesterMap' f g fm gn, Matrix.toLin_toMatrix]
  rw [eq]; omega
def collisionMass (f branch : (Polynomial K)) (points : Finset K) : ℕ :=
  ∑ x ∈ points, if 2≤branch.rootMultiplicity x then f.rootMultiplicity x else 0
theorem collision_le_twice_gcd {f branch : (Polynomial K)} (nonzero : branch≠0)
    (divisor : f∣branch) (points : Finset K) :
    collisionMass f branch points ≤ 2*(gcd f branch.derivative).natDegree := by
  have fn : f≠0 := fun z=>nonzero (zero_dvd_iff.mp (z ▸ divisor))
  have gn : gcd f branch.derivative≠0 := fun z=>fn (zero_dvd_iff.mp (z ▸ gcd_dvd_left f branch.derivative))
  apply le_trans _ (Nat.mul_le_mul_left 2
    (sum_rootMultiplicity_le_natDegree (gcd f branch.derivative) points))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · let k := min (f.rootMultiplicity x) (branch.rootMultiplicity x-1)
    have kf : ((Polynomial.X : (Polynomial K))-C x)^k∣f := (le_rootMultiplicity_iff fn).mp (min_le_left ..)
    have kb : ((Polynomial.X : (Polynomial K))-C x)^k∣branch.derivative :=
      (pow_dvd_pow _ (min_le_right ..)).trans
        (pow_sub_one_dvd_derivative_of_pow_dvd (branch.pow_rootMultiplicity_dvd x))
    have lower : k≤(gcd f branch.derivative).rootMultiplicity x :=
      (le_rootMultiplicity_iff gn).mpr (dvd_gcd kf kb)
    have hle : f.rootMultiplicity x≤branch.rootMultiplicity x :=
      (le_rootMultiplicity_iff nonzero).mpr ((f.pow_rootMultiplicity_dvd x).trans divisor)
    dsimp [k] at lower
    omega
  · omega
theorem stratum {F B : Polynomial (Polynomial K)} (divisor : F∣B)
    (T : Finset K) (places : K→Finset K)
    (good : ∀z∈T,B.map (evalRingHom z)≠0)
    (sep : F.resultant B.derivative F.natDegree (B.natDegree-1)≠0)
    {u v : ℕ} (fu : ∀ j,(F.coeff j).natDegree≤u) (bv : ∀ j,(B.coeff j).natDegree≤v) :
    (∑ z∈T, collisionMass (F.map (evalRingHom z)) (B.map (evalRingHom z)) (places z)) ≤
      2*((B.natDegree-1)*u+F.natDegree*v) := by
  have point (z : K) (hz : z∈T) := good z hz
  have single (z : K) (hz : z∈T) := collision_le_twice_gcd (point z hz)
    (map_dvd (mapRingHom (evalRingHom z)) divisor) (places z)
  have per (z : K) (hz : z∈T) : collisionMass (F.map (evalRingHom z)) (B.map (evalRingHom z)) (places z)
      ≤ 2*(F.natDegree+(B.natDegree-1) -
        (sylvester (F.map (evalRingHom z)) (B.derivative.map (evalRingHom z)) F.natDegree (B.natDegree-1)).rank) := by
    have d := single z hz
    change collisionMass (F.map _) (B.map _) _ ≤ 2*(gcd (F.map _) (B.map _).derivative).natDegree at d
    rw [derivative_map] at d
    have fn : F.map (evalRingHom z)≠0 := by
      intro eq
      apply point z hz
      obtain ⟨a,ha⟩ := divisor
      simp [ha,eq,Polynomial.map_mul]
    exact d.trans (Nat.mul_le_mul_left 2 (divisor_corank fn (gcd_dvd_left ..) (gcd_dvd_right ..)
      natDegree_map_le (natDegree_map_le.trans (natDegree_derivative_le _))))
  have total := sum_le_sum per
  rw [←mul_sum] at total
  have cor := sum_sylvester_coranks_le_resultant_natDegree F B.derivative F.natDegree (B.natDegree-1) T sep
  have fee := natDegree_resultant_le_of_coeff_natDegree_le F B.derivative F.natDegree (B.natDegree-1) u v fu
    (fun j=>by rw [coeff_derivative,mul_comm,show ((j:(Polynomial K))+1)=C ((j:K)+1) by simp]
               exact (natDegree_C_mul_le ..).trans (bv _))
  exact total.trans (Nat.mul_le_mul_left 2 (cor.trans fee))
omit [DecidableEq K] in
private theorem nonzero_resultant {F B : Polynomial (Polynomial K)} (dvd : F∣B)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable) :
    F.resultant B.derivative F.natDegree (B.natDegree-1)≠0 := by
  let a:=algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have inj : Function.Injective a := IsFractionRing.injective _ _
  have hf : F.map a≠0 := fun hz=>sep.ne_zero (zero_dvd_iff.mp (by
    have h := Polynomial.map_dvd a dvd
    rwa [hz] at h))
  have cop : IsCoprime (F.map a) (B.derivative.map a) := by
    rw [←derivative_map]
    exact (show IsCoprime (B.map a) (B.map a).derivative from sep).of_isCoprime_of_dvd_left
      (Polynomial.map_dvd a dvd)
  have actual := resultant_ne_zero (F.map a) (B.derivative.map a) cop
  have bound := natDegree_derivative_le B
  have padded : (F.map a).resultant (B.derivative.map a) F.natDegree (B.natDegree-1) ≠ 0 := by
    rw [←Nat.add_sub_of_le bound,←natDegree_map_eq_of_injective inj B.derivative,
      ←natDegree_map_eq_of_injective inj F,
      resultant_add_right_deg _ _ _ _ _ le_rfl,coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) actual
  rw [resultant_map_map] at padded
  exact fun hz=>padded (by rw [hz,map_zero])
theorem weighted {ι : Type*} [Fintype ι] (F : ι→Polynomial (Polynomial K)) (w : ι→ℕ)
    (positive : ∀ i, 0<w i) (B : Polynomial (Polynomial K)) (prod : B=∏i,F i)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable)
    (T : Finset K) (places : K→Finset K) (good : ∀ z∈T,B.map (evalRingHom z)≠0)
    {s t : ℕ} (xcap : (∑ i,w i*(F i).natDegree)≤2*s)
    (zcap : (∑ i,w i*CurvatureSquares.height (F i))≤2*t) :
    (∑ i,w i*(∑ z∈T,collisionMass ((F i).map (evalRingHom z)) (B.map (evalRingHom z)) (places z)))
       ≤ 16*s*t := by
  classical
  let u := ∑i,CurvatureSquares.height (F i)
  have xsum : (∑ i,(F i).natDegree)≤2*s :=
    (sum_le_sum (fun i _=>Nat.le_mul_of_pos_left _ (positive i))).trans xcap
  have bcap : B.natDegree≤2*s := by rw [prod]; exact (natDegree_prod_le ..).trans xsum
  have ucap : u≤2*t :=
    (sum_le_sum (fun i _=>Nat.le_mul_of_pos_left _ (positive i))).trans zcap
  have total : CurvatureSquares.height B≤u := by
    dsimp only [CurvatureSquares.height,u]
    rw [prod,map_prod]
    exact natDegree_prod_le ..
  let v := fun i=>CurvatureSquares.height (F i)
  have calc1 (i : ι) : (∑ z∈T,collisionMass ((F i).map (evalRingHom z)) (B.map (evalRingHom z)) (places z))
        ≤ 2*((B.natDegree-1)*v i+(F i).natDegree*u) := by
    have div : F i∣B := prod ▸ dvd_prod_of_mem F (mem_univ i)
    exact stratum div T places good (nonzero_resultant div sep)
      (CurvatureSquares.coeff_height (F i)) (fun j=>(CurvatureSquares.coeff_height B j).trans total)
  calc _ ≤ ∑ i,w i*(2*((B.natDegree-1)*v i+(F i).natDegree*u)) :=
             sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (calc1 i))
       _ = ∑ i, ((2*(B.natDegree-1))*(w i*v i)+(2*u)*(w i*(F i).natDegree)) := by
             apply sum_congr rfl; intro i _; ring
       _ = 2*(B.natDegree-1)*(∑i,w i*v i)+2*u*(∑i,w i*(F i).natDegree) := by
             rw [sum_add_distrib,←mul_sum,←mul_sum]
       _ ≤ (2*(2*s))*(2*t)+(2*(2*t))*(2*s) :=
             Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) zcap)
               (Nat.mul_le_mul (Nat.mul_le_mul_left _ ucap) xcap)
       _ = 16*s*t := by ring
omit [DecidableEq K] in
theorem tame_separable (p : ℕ) [CharP (FractionRing (Polynomial K)) p]
    {B : Polynomial (Polynomial K)} (sf : Squarefree B) (small : B.natDegree<p) :
    (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable := by
  let a:=algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have inj : Function.Injective a := IsFractionRing.injective _ _
  apply CurvatureSquares.separable_kernel B sf
  intro q _ div pos
  have bound := (natDegree_le_of_dvd div sf.ne_zero).trans_lt small
  have degree := natDegree_map_eq_of_injective inj q
  have ne := CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char p (q.map a)
    (by simpa only [degree] using pos) (by simpa only [degree] using bound)
  intro h
  exact ne (by rw [derivative_map,h,Polynomial.map_zero])
end Lower6960.BranchCollisions
end
end Merged_R6960BranchCollisions
section Merged_R6960MarkedRoot
noncomputable section
namespace Lower6960.MarkedRoot
open Polynomial Finset
open scoped Polynomial
variable {K : Type} [Field K] [DecidableEq K]
theorem sheet {F : (Polynomial K)} (degree : 2≤F.natDegree) (y : K) (root : F.eval y=0)
    (simple : F.derivative.eval y≠0) :
    ∃ H Q : (Polynomial K),F=(Polynomial.X-C y)*Q ∧ H.eval y=1 ∧ Q∣H ∧
      let e:=AdjoinRoot.mk F H
      e^2=e ∧ e≠0 ∧ e≠1 := by
  have fn : F≠0 := by intro eq; simp [eq] at degree
  obtain ⟨Q,eq⟩ := dvd_iff_isRoot.mpr root
  have qn : Q≠0 := fun h=>fn (by rw [eq,h,mul_zero])
  have qdeg : F.natDegree=1+Q.natDegree := by
    rw [eq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C]
  have qy : Q.eval y≠0 := by
    rw [eq,derivative_mul] at simple
    simpa using simple
  let H:=C (Q.eval y)⁻¹*Q
  have value : H.eval y=1 := by simp [H,qy]
  have hd : H.natDegree=Q.natDegree := natDegree_C_mul (inv_ne_zero qy)
  have hn : H≠0 := by intro h; simp [h] at value
  have div : Polynomial.X-C y∣H-1 := dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot,value])
  obtain ⟨G,fac⟩ := div
  have rel : F∣H*(H-1) := by
    refine ⟨C (Q.eval y)⁻¹*G,?_⟩
    rw [fac,eq]; unfold H; ring
  let e:=AdjoinRoot.mk F H
  have idemp : e^2=e := by
    have zero := AdjoinRoot.mk_eq_zero.mpr rel
    rw [map_mul,map_sub,map_one] at zero
    change e*(e-1)=0 at zero
    linear_combination zero
  refine ⟨H,Q,eq,value,dvd_mul_left ..,idemp,?_,?_⟩
  · intro zero
    have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp zero) hn
    omega
  · intro one
    have zero : AdjoinRoot.mk F (H-1)=0 := by rw [map_sub,map_one,one,sub_self]
    have dv := AdjoinRoot.mk_eq_zero.mp zero
    by_cases h : H-1=0
    · have he := sub_eq_zero.mp h
      rw [he,natDegree_one] at hd; omega
    · have hle := natDegree_le_of_dvd dv h
      have upper := natDegree_sub_le H 1
      rw [natDegree_one,_root_.max_zero] at upper; omega
end Lower6960.MarkedRoot
end
end Merged_R6960MarkedRoot
end

section
section Merged_R6960RetainedCompressionProjection
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K p)
open K1_14 (L FX Equation Seeds seedEmbedding graphEval atX)
open CurvatureSquares (Ordinate zView ordEval)
open KoalaRect (axisDegree axisDegree_le_iff)
open scoped Polynomial nonZeroDivisors
abbrev RationalOrdinate := Polynomial (Polynomial FX)
abbrev incl := algebraMap (Polynomial L) FX
private def graph : Seeds →+* (Polynomial FX) := (K1_14.frobeniusGraph (F := FX) p).toRingHom
def project (f : Equation) : RationalOrdinate := f.map graph
def intoFraction (P : Ordinate) : RationalOrdinate :=
  P.map ((mapRingHom incl).comp Bivariate.swap.toRingHom)
private theorem incl_inj : Function.Injective incl := IsFractionRing.injective (Polynomial L) FX
private theorem coeff_into (P : Ordinate) (i j : ℕ) :
    ((intoFraction P).coeff i).coeff j = incl ((Bivariate.swap (P.coeff i)).coeff j) := by
  simp [intoFraction]
private theorem into_degree (P : Ordinate) : (intoFraction P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective ((Polynomial.map_injective incl incl_inj).comp Bivariate.swap.injective) P
private theorem degree_project (f : Equation) (small : axisDegree f 0<p) :
    (project f).natDegree=f.natDegree := by
  by_cases nz : f=0
  · simp [nz,project]
  apply natDegree_map_of_leadingCoeff_ne_zero graph
  exact K1_14.frobeniusGraph_ne_zero p (by decide) f.leadingCoeff
    (leadingCoeff_ne_zero.mpr nz) (((axisDegree_le_iff f 0 _).mp le_rfl f.natDegree).trans_lt small)
private theorem projected_coeff (f : Equation) (i : ℕ) :
    ((project f).coeff i).natDegree≤axisDegree f 0+p*axisDegree f 1 := by
  rw [project, coeff_map]
  exact K1_14.frobeniusGraph_degree p _ _ (f.coeff i)
    ((axisDegree_le_iff f 0 _).mp le_rfl i) ((axisDegree_le_iff f 1 _).mp le_rfl i)
private theorem graph_eval (z : K) :
    (evalRingHom (seedEmbedding z)).comp graph=graphEval z := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [graph, K1_14.frobeniusGraph, graphEval]
  · intro i
    fin_cases i <;> simp [graph, K1_14.frobeniusGraph, graphEval]
theorem specialize_project (f : Equation) (z : K) :
    (project f).map (evalRingHom (seedEmbedding z))=f.map (graphEval z) := by
  rw [project, Polynomial.map_map, graph_eval]
theorem clear_abscissa (G : RationalOrdinate) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ intoFraction P=C (C (incl d))*G := by
  classical
  let S := G.support.sigma (fun i => (G.coeff i).support)
  let coeffs (x : Σ _ : ℕ, ℕ) : FX := (G.coeff x.1).coeff x.2
  let den := IsLocalization.commonDenom (nonZeroDivisors (Polynomial L)) S coeffs
  let ints := IsLocalization.integerMultiple (nonZeroDivisors (Polynomial L)) S coeffs
  let value (i j : ℕ) : (Polynomial L) := if h : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ S then ints ⟨⟨i,j⟩,h⟩ else 0
  let raw : Ordinate :=
    ∑ i∈G.support, monomial i (∑ j∈(G.coeff i).support, monomial j (value i j))
  let P := raw.map Bivariate.swap.toRingHom
  have degree (i j : ℕ) : (raw.coeff i).coeff j = value i j := by
    by_cases hi : i∈G.support
    · by_cases hj : j∈(G.coeff i).support
      · simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          hi, hj]
      · have hnot : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∉ S := fun m => hj (Finset.mem_sigma.mp m).2
        simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          hi, hj, value, hnot]
    · have hnot : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∉ S := fun m => hi (Finset.mem_sigma.mp m).1
      simp [raw, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        hi, value, hnot]
  refine ⟨den,P,nonZeroDivisors.coe_ne_zero den,?_⟩
  ext i j
  rw [coeff_into,show P.coeff i=Bivariate.swap (raw.coeff i) from coeff_map ..,
    Bivariate.swap_swap_apply, degree, coeff_C_mul, coeff_C_mul]
  by_cases h : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ S
  · have prop := IsLocalization.map_integerMultiple (nonZeroDivisors (Polynomial L)) S coeffs ⟨⟨i,j⟩,h⟩
    change incl (ints ⟨⟨i,j⟩,h⟩)=(den : (Polynomial L)) • (G.coeff i).coeff j at prop
    rw [Algebra.smul_def] at prop
    simpa only [value, dite_eq_left h] using prop
  · have zero : (G.coeff i).coeff j=0 := by
      by_contra ne
      have hj := mem_support_iff.mpr ne
      exact h (Finset.mem_sigma.mpr ⟨mem_support_iff.mpr (fun z => by simpa [z] using ne),hj⟩)
    simp [value, h,zero]
def specialize (P : Ordinate) (z : L) : Polynomial (Polynomial L) :=
  P.map (mapRingHom (evalRingHom z))
theorem eval_swap {F : Type*} [Field F] (Q : Polynomial (Polynomial F)) (z : F) :
    (Bivariate.swap Q).eval (C z) = Q.map (evalRingHom z) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, eval_add, hP, hQ, Polynomial.map_add]
  | monomial n a =>
    rw [Bivariate.swap_monomial, eval_mul, eval_C, eval_map_apply, map_monomial,
      coe_evalRingHom, C_mul_X_pow_eq_monomial]
theorem specialize_into (P : Ordinate) (z : L) :
    (intoFraction P).map (evalRingHom (incl (C z)))=(specialize P z).map incl := by
  ext i
  simp only [intoFraction, specialize, coeff_map, RingHom.comp_apply, coe_mapRingHom,
    coe_evalRingHom, eval_map]
  change (Bivariate.swap (P.coeff i)).eval₂ incl (incl (C z)) =
    incl ((P.coeff i).map (evalRingHom z))
  have mapped := Polynomial.hom_eval₂ (p := Bivariate.swap (P.coeff i))
    (f := RingHom.id (Polynomial L)) (g := incl) (C z)
  rw [RingHom.comp_id] at mapped
  rw [← mapped]
  exact congrArg incl (eval_swap (P.coeff i) z)
private theorem z_coeff (P : Ordinate) (i j : ℕ) :
    ((zView P).coeff j).coeff i = (Bivariate.swap (P.coeff i)).coeff j := by
  change ((Bivariate.swap (P.map Bivariate.swap.toRingHom)).coeff j).coeff i =
    (Bivariate.swap (P.coeff i)).coeff j
  rw [CurvatureSquares.coeff_swap, coeff_map]
  rfl
theorem integral_project_with_width (f : Equation) (nz : f≠0) (small : axisDegree f 0<p)
    (width : ℕ) (coeffs : ∀ i,((project f).coeff i).natDegree≤width) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤width ∧
      ∀ z : K, (specialize P (algebraMap K L z)).map incl = C (incl d)*f.map (graphEval z) := by
  obtain ⟨d,P,hd,eq⟩ := clear_abscissa (project f)
  have dn : incl d≠0 := (map_ne_zero_iff incl incl_inj).mpr hd
  have pn : project f≠0 := by
    intro z
    have hl := degree_project f small
    unfold project at z
    have killed := congrArg (fun V : RationalOrdinate => V.coeff f.natDegree) z
    have hp : graph f.leadingCoeff≠0 :=
      K1_14.frobeniusGraph_ne_zero p (by decide) _ (leadingCoeff_ne_zero.mpr nz)
        (((axisDegree_le_iff f 0 _).mp le_rfl f.natDegree).trans_lt small)
    exact hp (by simpa only [coeff_map,coeff_natDegree,coeff_zero] using killed)
  refine ⟨d,P,hd,fun h => ?_,?_,?_,?_⟩
  · rw [h,intoFraction,Polynomial.map_zero] at eq
    exact (mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr dn)) pn) eq.symm
  · rw [← into_degree P,eq,natDegree_C_mul (C_ne_zero.mpr dn),degree_project f small]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [z_coeff,coeff_zero]
    apply incl_inj
    rw [← coeff_into,eq,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      ((coeffs i).trans_lt hj),mul_zero,map_zero]
  · intro z
    have label : incl (C (algebraMap K L z))=seedEmbedding z := rfl
    rw [← specialize_into, label, eq, Polynomial.map_mul, Polynomial.map_C, specialize_project]
    simp only [coe_evalRingHom, eval_C]
theorem integral_project (f : Equation) (nz : f≠0) (small : axisDegree f 0<p) :
    ∃ (d : (Polynomial L)) (P : Ordinate), d≠0 ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤axisDegree f 0+p*axisDegree f 1 ∧
      ∀ z : K, (specialize P (algebraMap K L z)).map incl = C (incl d)*f.map (graphEval z) :=
  integral_project_with_width f nz small _ (projected_coeff f)
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionProjection
end

section
section Merged_R6960RetainedCompressionFactors
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K p)
open K1_14 (L FX Equation graphEval atX liftPoly)
open CurvatureSquares (Ordinate zView zView_inj ordEval)
open KoalaRect (axisDegree)
open RetainedShortening (Word)
open scoped Polynomial
structure MarkedFiber (P : Ordinate) (z : L) (S : (Polynomial L)) : Prop where
  full : (specialize P z).natDegree=P.natDegree
  separable : ((specialize P z).map incl).Separable
  root : (specialize P z).eval S=0
theorem split_fibre {P Q : Ordinate} {z : L} {S : (Polynomial L)}
    (pn : P≠0) (qn : Q≠0) (H : MarkedFiber (P*Q) z S) :
    MarkedFiber P z S ∨ MarkedFiber Q z S := by
  have eq : specialize (P*Q) z=specialize P z*specialize Q z := by simp [specialize]
  have pair : ((specialize P z).map incl*(specialize Q z).map incl).Separable := by
    simpa only [eq,Polynomial.map_mul] using H.separable
  have left := pair.of_mul_left
  have right := pair.of_mul_right
  have pz : specialize P z≠0 := fun h => left.ne_zero (by rw [h,Polynomial.map_zero])
  have qz : specialize Q z≠0 := fun h => right.ne_zero (by rw [h,Polynomial.map_zero])
  have sum := H.full
  rw [eq,natDegree_mul pn qn,natDegree_mul pz qz] at sum
  have pl : (specialize P z).natDegree≤P.natDegree := natDegree_map_le
  have ql : (specialize Q z).natDegree≤Q.natDegree := natDegree_map_le
  have zr := H.root
  rw [eq,eval_mul,mul_eq_zero] at zr
  exact zr.imp (fun root => ⟨by omega,left,root⟩) (fun root => ⟨by omega,right,root⟩)
theorem aggregate {ι : Type*} (P : Ordinate) (T : Finset ι) (z : ι → L) (S : ι → Polynomial L)
    (rate additive : ℕ) (nz : P≠0)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (S γ))
    (price : ∀ Q : Ordinate, Irreducible Q → Q∣P → ∀ U⊆T,
      (∀ γ∈U, MarkedFiber Q (z γ) (S γ)) →
      U.card≤rate*(zView Q).natDegree+additive*Q.natDegree) :
    T.card≤rate*(zView P).natDegree+additive*P.natDegree := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => exact (nz rfl).elim
  | unit P unit =>
    have empty : T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      have units : IsUnit (specialize P (z γ)) :=
        unit.map (mapRingHom (mapRingHom (evalRingHom (z γ))))
      exact (units.map (evalRingHom (S γ))).ne_zero (marks γ hγ).root
    simp [empty]
  | mul Q P qn irr ih =>
    let U := T.filter (fun γ => MarkedFiber Q (z γ) (S γ))
    let V := T\U
    have us : U⊆T := filter_subset _ _
    have vs : V⊆T := sdiff_subset
    have pU := ih _ qn (fun γ hγ => (mem_filter.mp hγ).2)
      (fun f hI hD R hR hM => price f hI (hD.trans (show Q ∣ P*Q from ⟨P, mul_comm P Q⟩)) R (hR.trans us) hM)
    have pV := price P irr (show P ∣ P*Q from ⟨Q,rfl⟩) V vs (by
      intro γ hγ
      exact (split_fibre irr.ne_zero qn (marks γ (vs hγ))).resolve_right
        (fun h => (mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨vs hγ,h⟩)))
    change U.card≤rate*(zView Q).natDegree+additive*Q.natDegree at pU
    have sum := card_sdiff_add_card_eq_card us
    change V.card+U.card=T.card at sum
    rw [map_mul,natDegree_mul ((map_ne_zero_iff _ zView_inj).mpr irr.ne_zero)
      ((map_ne_zero_iff _ zView_inj).mpr qn),natDegree_mul irr.ne_zero qn]
    simp only [Nat.mul_add]
    omega
theorem no_zero_degree {P : Ordinate} {z : L} {S : (Polynomial L)}
    (H : MarkedFiber P z S) : 0<P.natDegree := by
  by_contra! hm
  have hz : (specialize P z).natDegree=0 := H.full.trans (Nat.eq_zero_of_le_zero hm)
  have eq := eq_C_of_natDegree_eq_zero hz
  have h := H.root
  rw [eq,eval_C] at h
  exact H.separable.ne_zero (by rw [eq,h,C_0,Polynomial.map_zero])
private theorem specialize_constant {P : Ordinate} (zero : (zView P).natDegree=0) (z : L) :
    specialize P z=specialize P 0 := by
  apply Polynomial.map_injective incl (IsFractionRing.injective (Polynomial L) FX)
  rw [← specialize_into,← specialize_into]
  ext i
  have coeffz : (Bivariate.swap (P.coeff i)).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((CurvatureSquares.coeff_caps P i).2.trans (zero.le))
  have eq : (intoFraction P).coeff i=C (incl ((Bivariate.swap (P.coeff i)).coeff 0)) := by
    simp only [intoFraction,coeff_map,RingHom.comp_apply,coe_mapRingHom]
    change (Bivariate.swap (P.coeff i)).map incl = _
    conv_lhs => rw [eq_C_of_natDegree_eq_zero coeffz]
    rw [Polynomial.map_C]
  simp only [coeff_map,coe_evalRingHom,eq,eval_C]
theorem constant_price {ι : Type*} (P : Ordinate) (T : Finset ι)
    (z : ι → L) (S : ι → Polynomial L) (inj : Set.InjOn S (T:Set ι))
    (zero : (zView P).natDegree=0) (marks : ∀ γ∈T, MarkedFiber P (z γ) (S γ)) :
    T.card≤P.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with em | ⟨γ,hγ⟩
  · simp [em]
  let Q := specialize P 0
  have qn : Q≠0 := by
    intro ne
    have h := (marks γ hγ).separable.ne_zero
    rw [specialize_constant zero,show specialize P 0=0 from ne,Polynomial.map_zero] at h
    exact h rfl
  have D : Q.natDegree=P.natDegree := by
    simpa only [specialize_constant zero (z γ),Q] using (marks γ hγ).full
  rw [← D, ← card_image_of_injOn inj]
  apply Polynomial.card_le_degree_of_subset_roots (p:=Q)
  intro v hv
  obtain ⟨η,hη,rfl⟩ := mem_image.mp hv
  exact (Polynomial.mem_roots qn).mpr (by
    simpa only [Polynomial.IsRoot,specialize_constant zero (z η),Q] using (marks η hη).root)
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionFactors
section Merged_R6960MarkedEvaluationLedger
namespace Lower6960.MarkedEvaluation
open RetainedCompression
def rate (e:ℕ) := (9*e+2)*(e-1)+2*e-1
theorem price {N e s t loss obstructions ordinary meromorphic rank pole : ℕ}
    (positive : 0<s) (ep : 0<e) (rank_bound : rank+s≤e*s)
    (collision : loss≤8*s*t) (surface : obstructions≤s+s*t) (constants : s≤ordinary)
    (lift : N*s+ordinary≤loss+obstructions+meromorphic)
    (generated : meromorphic≤rank+pole) (orbit : e*pole≤N*rank) :
    N≤9*e*t+e*(e-1) := by
  have before : N*s+ordinary ≤ 8*s*t+(s+s*t)+(rank+pole) :=
    lift.trans (Nat.add_le_add (Nat.add_le_add collision surface) generated)
  have cancel : N*s ≤ 8*s*t+s*t+rank+pole := by omega
  have scaled := Nat.mul_le_mul_left e cancel
  have share := Nat.mul_le_mul_left N rank_bound
  have rankCost:=Nat.mul_le_mul_left e rank_bound
  have first : (N*s)*e ≤ (8*s*t+s*t)*e+e*rank+N*rank := by
    calc _ = e*(N*s) := Nat.mul_comm ..
         _ ≤ _ := scaled.trans (by nlinarith only [orbit])
  have paid : N*s+s*e≤9*e*t*s+(e*e)*s := by nlinarith only [first,share,rankCost]
  have equal : 9*e*t*s+(e*e)*s=(9*e*t+e*(e-1))*s+s*e := by
    obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
    rw [eq,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
  rw [equal] at paid
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right paid) positive
end Lower6960.MarkedEvaluation
end Merged_R6960MarkedEvaluationLedger
end

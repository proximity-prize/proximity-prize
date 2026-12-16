import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.PriceRows
import ProximityPrize.SubmissionBinaryLower.RectCover
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6402T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.B6401KerD2

-- Source unit ExteriorNativeContent6407.lean
section UnitOfExteriorNativeContent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6407Table4Common B6407Table4Common.KerD45Data
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def spatialContent (D : KerD45Data) : K[X] :=
  EuclideanDomain.gcd (D.gj 2) (EuclideanDomain.gcd (D.gj 1) (D.gj 0))


theorem content_dvd_g2 (D : KerD45Data) : spatialContent D∣D.gj 2 :=
  EuclideanDomain.gcd_dvd_left _ _



end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end UnitOfExteriorNativeContent6407

-- Source unit ExteriorNativePoints6407.lean
section UnitOfExteriorNativePoints6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6407Table4Common
open B6407ExteriorHasse B6407MixedRegular B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable abbrev ι : K→+*L := algebraMap K L


theorem syzygy_derivative {D : KerD45Data} (S : KerD45Syzygy D) (j : Fin 3) :
    (D.gj j*S.R).derivative=(S.p.comp (X^2))*((D.Pj j).comp (X^2)) := by
  have h := congrArg (fun f : K[X] => f.comp (X^2)) (S.hsyz j)
  simp only [add_comp,mul_comp,zero_comp] at h
  unfold KerD45Data.gj KerD45Syzygy.R
  rw [derivative_mul,syzygy_numerator_derivative,syzygy_numerator_derivative]
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination h-two*((S.p.comp (X^2))*((D.Pj j).comp (X^2)))+
    two*(X*(D.Bj j).comp (X^2)*S.c.comp (X^2))

theorem gj_derivative (D : KerD45Data) (j : Fin 3) :
    (D.gj j).derivative=(D.Bj j).comp (X^2) :=
  syzygy_numerator_derivative _ _

private theorem map_op (a κ J : K[X]) :
    (op a κ J).map ι=op (a.map ι) (κ.map ι) (J.map ι) := by
  simp only [op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,←derivative_map,←hasseDeriv_map]


private theorem gcd_of_joint_roots (a b : K[X]) (x : L)
    (ha : (a.map ι).eval x=0) (hb : (b.map ι).eval x=0) :
    ((EuclideanDomain.gcd a b).map ι).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [ha,hb]

theorem map_locator_at (x : L) (outside : ∀ i : I,ι (BinaryIRSProfile.domain i)≠x) :
    (Ndom.map ι).eval x≠0 := by
  unfold Ndom
  rw [Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (outside i))








end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end UnitOfExteriorNativePoints6407

-- Source unit PriceCells.lean
section UnitOfPriceCells
set_option Elab.async false

/-! The eight added inequalities come from the exceptional-fibre count
and membership in a rectangle of the price subdivision. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PriceCells
open B6402PriceRows B6402RectCover B6402LinearCertificate B6402IntFarkas
set_option autoImplicit false
set_option maxHeartbeats 1500000

def one (j : ℕ) (a b : ℚ) : Row := ⟨[(j,a)],b⟩
def two (i j : ℕ) (a b d : ℚ) : Row := ⟨[(i,a),(j,b)],d⟩

private theorem singleton {n : ℕ} (x : Fin n → ℚ) (i : ℕ) (hi : i< n) (a : ℚ) :
    (∑ t : Fin n,(if i=t.val then a else 0)*x t)=a*x ⟨i,hi⟩ := by
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
  · simp
  · intro j _ h
    have ne : i≠j.val := fun hz => h (Fin.ext hz.symm)
    simp [ne]
  · simp

private theorem value_one {n : ℕ} (x : Fin n → ℚ) (i : ℕ) (a b : ℚ) (hi : i< n) :
    lhs (one i a b) x=a*x ⟨i,hi⟩ := by
  simpa only [lhs,dot,one,coeff,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using singleton x i hi a

private theorem value_two {n : ℕ} (x : Fin n → ℚ) (i j : ℕ) (a b c : ℚ) (hi : i< n) (hj : j< n) :
    lhs (two i j a b c) x=a*x ⟨i,hi⟩+b*x ⟨j,hj⟩ := by
  simp only [lhs,dot,two,coeff,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    add_mul,Finset.sum_add_distrib,singleton x i hi,singleton x j hj]

def extra (n : ℕ) (b : Box) : List Row :=
  [two 2 n (-1) 1 0, two (n-1) n (-1048575) 2097152 (1-5*1048575),
   one 2 (-1) (-b.p.lo),one 2 1 b.p.hi,one (n-1) (-1) (-b.c.lo),one (n-1) 1 b.c.hi,
   one n (-1) (-b.v.lo),one n 1 b.v.hi]

def cell (ub eq : Array SparseRow) (n : ℕ) (b : Box) := baseRows ub eq ++ (extra n b).toArray

theorem sat {n : ℕ} (big : 2< n) (x : Fin n → ℚ) (v : ℚ) (b : Box)
    (inside : Contains b (x ⟨2,big⟩) (x ⟨n-1,by omega⟩) v)
    (order : v≤ x ⟨2,big⟩) (degree : 2097152*v≤(x ⟨n-1,by omega⟩-5)*1048575+1) :
    ∀ r∈extra n b,lhs r (extend x v)≤ r.bound := by
  have h2 : 2< n+1 := by omega
  have hlast : n-1< n := by omega
  have hlast' : n-1< n+1 := by omega
  have hn : n< n+1 := by omega
  intro r hr
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases inside with ⟨⟨pl,ph⟩,⟨cl,ch⟩,vl,vh⟩
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | rw [value_two _ _ _ _ _ _ h2 hn]
    | rw [value_two _ _ _ _ _ _ hlast' hn]
    | rw [value_one _ _ _ _ h2]
    | rw [value_one _ _ _ _ hlast']
    | rw [value_one _ _ _ _ hn]
  all_goals simp only [extend,dite_eq_left big,dite_eq_left hlast,dite_eq_right (lt_irrefl n),one,two,one_mul,neg_one_mul]
  all_goals linarith


end ProximityPrize.SubmissionBinaryLower.B6402PriceCells
end UnitOfPriceCells

-- Source unit PriceTarget.lean
section UnitOfPriceTarget
set_option Elab.async false

/-! Interpret the numerical target of a dual certificate as the actual
graded budget, in the coordinates returned by the native profile theorem. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PriceTarget
open B6402LinearCertificate B6402PriceRows B6402EndpointBudget
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Values where
  f0 : ℚ
  f1 : ℚ
  f2 : ℚ
  f3 : ℚ
  excess : ℚ
  c : ℚ
  v : ℚ
  bound : ℚ
  deriving DecidableEq,Repr

def values (p : Plan) (h : ℚ) : Values :=
  let t := (p.cap:ℚ)-p.s*h
  let m2 := (p.m:ℚ)*p.m
  ⟨cost p t h 0/m2,cost p t h 1/m2,(cost p t h 2+regCost p t h)/m2,
   cost p t h 3/m2,B6402EndpointBudget.excess p t/m2,-(slope p*(t+1)),
   (badCost p t h-regCost p t h)/m2,rhs p h⟩

def Values.row (a : Values) (n : ℕ) : Row :=
   ⟨[(0,a.f0),(1,a.f1),(2,a.f2),(3,a.f3),(4,a.excess),(n-1,a.c),(n,a.v)],a.bound⟩

theorem objective {n : ℕ} (hn : 5≤ n) (p : Plan) (h : ℚ) (x : Fin n → ℚ) (v : ℚ) :
    B6402LinearCertificate.lhs ((values p h).row n) (extend x v)=
      B6402EndpointBudget.lhs p h (x ⟨0,by omega⟩) (x ⟨1,by omega⟩) (x ⟨2,by omega⟩) (x ⟨3,by omega⟩)
        (x ⟨4,by omega⟩) (x ⟨n-1,by omega⟩) v := by
  rw [row_lhs]
  have h0 : 0< n := by omega
  have h1 : 1< n := by omega
  have h2 : 2< n := by omega
  have h3 : 3< n := by omega
  have h4 : 4< n := by omega
  have he : n-1< n := by omega
  have outer : ∀ k< n,k< n+1 := by omega
  simp only [Values.row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    dite_eq_left (outer _ h0),dite_eq_left (outer _ h1),dite_eq_left (outer _ h2),
    dite_eq_left (outer _ h3),dite_eq_left (outer _ h4),dite_eq_left (outer _ he),dite_eq_left (Nat.lt_succ_self n),
    extend,dite_eq_left h0,dite_eq_left h1,dite_eq_left h2,dite_eq_left h3,dite_eq_left h4,
    dite_eq_left he,dite_eq_right (lt_irrefl n)]
  unfold B6402EndpointBudget.lhs values; ring



end ProximityPrize.SubmissionBinaryLower.B6402PriceTarget
end UnitOfPriceTarget

-- Source unit WeightedEndpoint.lean
section UnitOfWeightedEndpoint
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open B6401Params B6401ContactKerD B6402LocalMoments B6402DimensionBudget B6402OrderProfile
open B6402ProfileBudget B6402ProfileCosts B6402EndpointBudget B6402LinearCertificate B6402PriceRows
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

def weightedCost (p : Plan) (d k : ℕ) (t h : ℚ) : ℚ :=
  let mk := mult p.m d k
  let r := (rankKerD (mk-k) (p.s-1):ℚ)
  ((rankKerD mk p.s:ℚ)-r)*(t+1)+h*r-
    (p.q:ℚ)*((localMoment mk p.s:ℚ)-localMoment (mk-k) (p.s-1))

def target (p : Plan) (d : ℕ) (h : ℚ) : Row :=
  let t := (p.cap:ℚ)-p.s*h
  let f k := weightedCost p d k t h/((p.m:ℚ)*p.m)
  ⟨[(0,f 0),(1,f 1),(2,f 2),(3,f 3),(22,-slope p*(t+1))],rhs p h⟩

def holds (p : Plan) (d : ℕ) (h : ℚ) (x : Fin 23 → ℚ) : Prop :=
  B6402LinearCertificate.lhs (target p d h) x < (target p d h).bound






end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
end UnitOfWeightedEndpoint

-- Source unit B6407CapSound.lean
section UnitOfB6407CapSound
set_option Elab.async false
/-! Apply the retuned ArkLib or P64 certificate to original labels. The two
branch implications are adapted from the published 6401 integer verifier. -/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407CapSound
open B6401Params B6401ContactKerD B6401ResultantOrd B6407FarkasVerifier B6407HybridP64 B6407IntFarkas
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators
set_option maxHeartbeats 1600000
private lemma checkSideP64_card_le
    (u₀ u₁ : Idx → Fld) (d m B H W_Phi DeltaMax q₀ : ℕ) (w : CapWitness)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (hside_b : checkSideP64 d m B W_Phi DeltaMax q₀ w = true)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0)
    (hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤ W_Phi)
    (hB : Φ.natDegree ≤ B)
    (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ H)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hΦgap : ∀ z ∈ S,
      (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
        (∑ i ∈ Az z, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
        (2 * m : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ (DeltaMax : ℤ)) :
    (S.card : ℚ) ≤
      (((w.Cd + max ((4 * W_Phi) / wY) (4 * B) + B + 1 : ℕ) : ℚ) / (1 : ℕ)) * (H : ℚ) +
      ((((w.Cd + max ((4 * W_Phi) / wY) (4 * B) + B) * q₀ * B + w.Ch * B : ℕ) : ℚ) / (1 : ℕ)) := by
  unfold checkSideP64 at hside_b
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hside_b
  rcases hside_b with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hFΦ⟩, hFaux⟩, hh0⟩, hqaux⟩, hM0pos⟩, hBmul⟩, hC0h⟩, h4Bq⟩,
    hslack⟩, hP0⟩, hM0eq⟩, hMh⟩, hCd_ark⟩, hCd_light⟩, hCd_c7⟩, hCd_c6⟩, hCh_aux⟩, hCh_light⟩,
    hCh_ark⟩, hCh_c7⟩, hCh_c6⟩
  set M_W : ℕ := (4 * W_Phi) / wY
  set M_B : ℕ := max M_W (4 * B)
  set N_eff : ℕ := (B6407HybridP64.A - wY) + DeltaMax
  set tNum : ℕ := N - wY
  set tDen : ℕ := B6407HybridP64.A - wY
  have htDen : 0 < tDen := by norm_num [tDen, B6407HybridP64.A, wY]
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have hM0Q : (0 : ℚ) < (w.M0 : ℚ) := by exact_mod_cast hM0pos
  have hFld : Fintype.card Fld = 2 ^ 192 := BF64.card_ext3
  have hFΦ' : 2 * B * W_Phi < Fintype.card Fld := by
    rw [hFld]; exact lt_trans hFΦ (by norm_num)
  have hFaux' : (4 * W_Phi / wY + B) * (4 * W_Phi) < Fintype.card Fld := by
    rw [hFld]; exact lt_trans hFaux (by norm_num)
  have hP0Z : 8 * (wY : ℤ) * w.slack * (w.h0 + 1 : ℤ) ^ 2 +
      16 * (wY : ℤ) * ((B6407HybridP64.A : ℤ) - wY + 10000) * (w.h0 + 1 : ℤ) + ((wY : ℤ) + 2) ^ 2 ≤
      64 * (wY : ℤ) * w.P0 * (w.h0 + 1 : ℤ) ^ 2 := by
    have hsub : ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY := by norm_num [B6407HybridP64.A, wY]
    have hZ : ((8 * wY * w.slack * (w.h0 + 1) ^ 2 +
        16 * wY * (B6407HybridP64.A - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 : ℕ) : ℤ) ≤
        ((64 * wY * w.P0 * (w.h0 + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hP0
    push_cast [hsub] at hZ; exact hZ
  have hM0Z : (w.M0 : ℤ) + w.P0 = (B6407HybridP64.A : ℤ) - wY := by
    have hsub : ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY := by norm_num [B6407HybridP64.A, wY]
    have hZ : ((w.M0 + w.P0 : ℕ) : ℤ) = ((B6407HybridP64.A - wY : ℕ) : ℤ) := by exact_mod_cast hM0eq
    push_cast [hsub] at hZ; exact hZ
  have hNeffZ : (N_eff : ℤ) = (B6407HybridP64.A : ℤ) - wY + DeltaMax := by
    dsimp only [N_eff]; push_cast [show ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY by norm_num [B6407HybridP64.A, wY]]; rfl
  have hCd_arkQ : (2 * (w.h0 : ℚ) - 1) + (((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) *
      (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ)) ≤ (w.Cd : ℚ) := by
    have h2h : 1 ≤ 2 * w.h0 := by linarith
    have h2w : 1 ≤ 2 * wY := by norm_num [wY]
    have hQ : (((2 * w.h0 - 1) * tDen + tNum * (1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))) : ℕ) : ℚ) ≤
        (w.Cd : ℚ) * (tDen : ℚ) := by exact_mod_cast hCd_ark
    push_cast [Nat.cast_sub h2h, Nat.cast_sub h2w] at hQ
    change (2 * (w.h0 : ℚ) - 1) + ((tNum : ℚ) / (tDen : ℚ)) * _ ≤ (w.Cd : ℚ)
    have hne : (tDen : ℚ) ≠ 0 := htDenQ.ne'
    rw [show (2 * (w.h0 : ℚ) - 1) + ((tNum : ℚ) / (tDen : ℚ)) *
          (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ)) =
        ((2 * (w.h0 : ℚ) - 1) * (tDen : ℚ) + (tNum : ℚ) *
          (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ))) / (tDen : ℚ) by
      rw [add_div, mul_div_cancel_right₀ _ hne, mul_div_right_comm]]
    rw [div_le_iff₀ htDenQ]; linarith
  have hCd_c7Q : ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) ≤ (w.Cd : ℚ) := by
    have hQ : ((2 * N_eff * N * 4 + N * w.M0 : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (w.M0 : ℚ) := by exact_mod_cast hCd_c7
    rw [show ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) =
        (((2 * N_eff * N * 4 : ℕ) : ℚ) + (N : ℚ) * (w.M0 : ℚ)) / (w.M0 : ℚ) by
      rw [add_div, mul_div_cancel_right₀ _ hM0Q.ne']]
    rw [div_le_iff₀ hM0Q]; push_cast at hQ ⊢; linarith
  have hCd_c6Q : ((16 * N_eff * N : ℕ) : ℚ) / (10000 ^ 2 : ℚ) + (N : ℚ) ≤ (w.Cd : ℚ) := by
    have hQ : ((16 * N_eff * N + N * 10000 ^ 2 : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (10000 ^ 2 : ℚ) := by exact_mod_cast hCd_c6
    rw [show ((16 * N_eff * N : ℕ) : ℚ) / (10000 ^ 2 : ℚ) + (N : ℚ) =
        (((16 * N_eff * N : ℕ) : ℚ) + (N : ℚ) * (10000 ^ 2 : ℚ)) / (10000 ^ 2 : ℚ) by ring]
    rw [div_le_iff₀ (by norm_num)]; push_cast at hQ ⊢; linarith
  have hCh_lightQ : ((174467966062 : ℕ) : ℚ) / ((w.h0 + 1 : ℕ) : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hCh_light
  have hCh_arkQ : (q₀ : ℚ) * ((((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) ≤ (w.Ch : ℚ) := by
    have hQ : ((q₀ * (tNum + (N - wY - 1) * tDen) : ℕ) : ℚ) ≤ (w.Ch : ℚ) * (tDen : ℚ) := by exact_mod_cast hCh_ark
    change (q₀ : ℚ) * (((tNum : ℚ) / (tDen : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) ≤ (w.Ch : ℚ)
    rw [show (q₀ : ℚ) * (((tNum : ℚ) / (tDen : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) =
        ((q₀ : ℚ) * ((tNum : ℚ) + ((N - wY - 1 : ℕ) : ℚ) * (tDen : ℚ))) / (tDen : ℚ) by field_simp [htDenQ.ne']]
    rw [div_le_iff₀ htDenQ]; push_cast at hQ; linarith
  have hCh_c7Q : ((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (w.M0 : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ hM0Q]; exact_mod_cast hCh_c7
  have hCh_c6Q : ((2 * N_eff * (4 * q₀ + 1) : ℕ) : ℚ) / (10000 : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hCh_c6
  have hp64 := hybrid_p64_card_le u₀ u₁ q₀ hq₀ Φ B H W_Phi m DeltaMax hΦ hB hH hWΦ hFΦ' hFaux'
    S P Az hP hcurve hcard hmatch hbad hΦgap
    24 36 610 174467966062 cert220000_6407 count220000_6407 (by norm_num)
    w.h0 w.q_aux w.slack w.P0 w.M0 N_eff hh0 hqaux hM0pos hBmul hC0h h4Bq hslack hP0Z hM0Z hNeffZ hMh
    (w.Cd : ℚ) (w.Ch : ℚ) hCd_arkQ (by exact_mod_cast hCd_light) hCd_c7Q hCd_c6Q
    (by exact_mod_cast hCh_aux) hCh_lightQ hCh_arkQ hCh_c7Q hCh_c6Q
  dsimp only at hp64
  have hrew' : (w.Cd : ℚ) * ((H : ℚ) + (q₀ : ℚ) * (B : ℚ)) +
      ((max (4 * W_Phi / wY : ℕ) (4 * B) : ℕ) + (B : ℚ)) * ((H : ℚ) + (q₀ : ℚ) * (B : ℚ)) +
      (w.Ch : ℚ) * (B : ℚ) + (H : ℚ) =
      (((w.Cd + M_B + B + 1 : ℕ) : ℚ) / (1 : ℕ)) * (H : ℚ) +
      ((((w.Cd + M_B + B) * q₀ * B + w.Ch * B : ℕ) : ℚ) / (1 : ℕ)) := by
    dsimp only [M_B, M_W]; push_cast; ring
  rw [hrew'] at hp64
  exact hp64

private lemma arklib_alg (B H q₀ tNum tDen psi c0 : ℚ) (htDen : tDen ≠ 0) :
    (2 * B - 1) * H + (tNum / tDen) * (q₀ * B + H * psi) + q₀ * c0 * B =
    (((2 * B - 1) * tDen + tNum * psi) / tDen) * H +
    ((tNum * q₀ * B + q₀ * c0 * B * tDen) / tDen) := by
  field_simp [htDen]; ring

private lemma arklib_eq_ratio (wY_ N_ A_ B H q₀ : ℕ)
    (hB1 : 1 ≤ B) (h2wY1 : 1 ≤ 2 * wY_) (htDen : 0 < A_ - wY_) :
    let tNum : ℕ := N_ - wY_
    let tDen : ℕ := A_ - wY_
    let psi : ℕ := 1 + (2 * wY_ - 1) * (2 * B - 1) + 2 * (B - (2 * wY_ + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N_ - wY_ - 1) * B * tDen
    (2 * (B : ℚ) - 1) * (H : ℚ) +
      (((tNum : ℕ) : ℚ) / ((tDen : ℕ) : ℚ)) * ((q₀ : ℚ) * (B : ℚ) + (H : ℚ) *
        (1 + (2 * (wY_ : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY_ + 1) : ℕ) : ℚ))) +
      (q₀ : ℚ) * ((N_ - wY_ - 1 : ℕ) : ℚ) * (B : ℚ) =
    (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  intro tNum tDen psi kHNum k0Num
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have h2B1 : 1 ≤ 2 * B := by omega
  have hpsiQ : 1 + (2 * (wY_ : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY_ + 1) : ℕ) : ℚ) = (psi : ℚ) := by
    dsimp only [psi]
    push_cast [Nat.cast_sub h2wY1, Nat.cast_sub h2B1]
    ring
  have hkH_cast : (kHNum : ℚ) = (2 * (B : ℚ) - 1) * (tDen : ℚ) + (tNum : ℚ) * (psi : ℚ) := by
    dsimp only [kHNum]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2B1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hk0_cast : (k0Num : ℚ) =
      (tNum : ℚ) * (q₀ : ℚ) * (B : ℚ) + (q₀ : ℚ) * ((N_ - wY_ - 1 : ℕ) : ℚ) * (B : ℚ) * (tDen : ℚ) := by
    dsimp only [k0Num]
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [hpsiQ, hkH_cast, hk0_cast]
  exact arklib_alg (B : ℚ) (H : ℚ) (q₀ : ℚ) (tNum : ℚ) (tDen : ℚ) (psi : ℚ) ((N_ - wY_ - 1 : ℕ) : ℚ) htDenQ.ne'

private lemma arklib_H_le_ratio (wY_ N_ A_ B H q₀ : ℕ)
    (hB1 : 1 ≤ B) (htDen : 0 < A_ - wY_) :
    let tNum : ℕ := N_ - wY_
    let tDen : ℕ := A_ - wY_
    let psi : ℕ := 1 + (2 * wY_ - 1) * (2 * B - 1) + 2 * (B - (2 * wY_ + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N_ - wY_ - 1) * B * tDen
    (H : ℚ) ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  intro tNum tDen psi kHNum k0Num
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have h1 : (1 : ℚ) ≤ ((kHNum : ℕ) : ℚ) / (tDen : ℚ) := by
    rw [le_div_iff₀ htDenQ, one_mul]
    have h2B_ge : 1 ≤ 2 * B - 1 := by omega
    have : tDen ≤ kHNum := Nat.le_trans (Nat.le_mul_of_pos_left tDen h2B_ge) (Nat.le_add_right _ _)
    exact_mod_cast this
  have h2 : (0 : ℚ) ≤ ((k0Num : ℕ) : ℚ) / (tDen : ℚ) := by positivity
  have hH0 : (0 : ℚ) ≤ (H : ℚ) := by positivity
  calc (H : ℚ) = 1 * (H : ℚ) + 0 := by ring
    _ ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hH0) h2

private lemma checkArklib_card_le
    (u₀ u₁ : Idx → Fld) (B H q₀ : ℕ) (hq₀pos : 1 ≤ q₀) (hB1 : 1 ≤ B)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0) (hB : Φ.natDegree ≤ B) (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ H)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    let tNum : ℕ := N - wY
    let tDen : ℕ := B6407HybridP64.A - wY
    let psi : ℕ := 1 + (2 * wY - 1) * (2 * B - 1) + 2 * (B - (2 * wY + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N - wY - 1) * B * tDen
    (S.card : ℚ) ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  have hark := card_le_of_biPoly_pow u₀ u₁ q₀ hq₀pos Φ B H hΦ hB hH S P Az
    hP hcurve hcard (fun z hz i hi => (hmatch z hz i).mp hi) hbad
  have htDen : 0 < B6407HybridP64.A - wY := by norm_num [B6407HybridP64.A, wY]
  have h2wY1 : 1 ≤ 2 * wY := by norm_num [wY]
  have hark_eq : arklibBoundPowQ q₀ B H = _ := arklib_eq_ratio wY N B6407HybridP64.A B H q₀ hB1 h2wY1 htDen
  rw [hark_eq] at hark
  exact hark.trans (max_le (arklib_H_le_ratio wY N B6407HybridP64.A B H q₀ hB1 htDen) le_rfl)


theorem priced_labels
    (u₀ u₁ : Idx → Fld) (m B H W_Phi DeltaMax q₀ cap : ℕ) (w : CapWitness)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (checked : Binary6407NativeCaps.allowance m B W_Phi DeltaMax q₀ H cap w=true)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0)
    (hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤ W_Phi)
    (hB : Φ.natDegree ≤ B)
    (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ H)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hΦgap : ∀ z ∈ S,
      (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
        (∑ i ∈ Az z, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
        (2 * m : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ (DeltaMax : ℤ)) :
    (S.card : ℚ) ≤ (cap : ℚ) := by
  by_cases hh : w.useP64=true
  · simp only [Binary6407NativeCaps.allowance,hh,if_true,Bool.and_eq_true,decide_eq_true_eq] at checked
    have hside := checkSideP64_card_le u₀ u₁ 1 m B H W_Phi DeltaMax q₀ w hq₀ checked.1 Φ hΦ hWΦ hB hH S P Az hP hcurve hcard hmatch hbad hΦgap
    simp only [Nat.cast_one,div_one] at hside
    apply hside.trans
    have hbudget := checked.2
    rw [Nat.add_assoc] at hbudget
    exact_mod_cast hbudget
  · simp only [Binary6407NativeCaps.allowance,if_neg hh,decide_eq_true_eq] at checked
    have hq : 1≤ q₀ := by omega
    have hark := checkArklib_card_le u₀ u₁ B H q₀ hq checked.1 Φ hΦ hB hH S P Az hP hcurve hcard hmatch hbad
    apply hark.trans
    let den := B6407HybridP64.A-wY
    let num := N-wY
    let psi := 1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
    let k := (2*B-1)*den+num*psi
    let c := num*q₀*B+q₀*(N-wY-1)*B*den
    change ((k:ℚ)/(den:ℚ))*(H:ℚ)+(c:ℚ)/(den:ℚ)≤(cap:ℚ)
    rw [div_mul_eq_mul_div,←add_div]
    apply (div_le_iff₀ (by decide : (0:ℚ)<(den:ℚ))).mpr
    have hprice : k*H+c≤ cap*den := by
      simpa only [k,c,den,num,psi,N,wY,B6407HybridP64.A,Nat.add_assoc] using checked.2
    exact_mod_cast hprice

end B6407CapSound
end ProximityPrize.SubmissionBinaryLower
end UnitOfB6407CapSound

-- Source unit WeightedSlot.lean
section UnitOfWeightedSlot
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402EndpointBudget
open B6402OrderProfile B6402ResidualGap P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (A linePow BadOn6407)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Ticket where
  plan : Plan
  d : ℕ
  WP : ℕ
  B : ℕ
  D : ℕ
  witness : B6407IntFarkas.CapWitness

def slotBudget (q : ℕ) := q*2100000000000000000

def soundTicketBand (gapLo gapHi budget : ℕ) (t : Ticket) (q : ℕ) : Bool :=
  let p := t.plan
  let h := 1902+q
  decide (p.q=q ∧ 0< p.m ∧ t.d≤ p.m ∧ 1≤ p.s ∧ p.lo< p.hi ∧ p.hi*wY≤ p.WFhi ∧
    p.WFhi≤ p.W ∧ p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤ p.cap ∧
    (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) ∧
    p.W+p.s*(p.WFhi-(wY-1))≤ t.WP ∧ t.WP/wY≤ t.B ∧ p.s*gapHi≤ t.D) &&
  Binary6407NativeCaps.allowance (p.m-t.d) t.B t.WP t.D q p.cap budget t.witness

def soundTicketFor (gapHi : ℕ) (t : Ticket) (q : ℕ) : Bool :=
  soundTicketBand 20972 gapHi (slotBudget q) t q

def soundTicket := soundTicketFor 62914




end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
end UnitOfWeightedSlot

-- Source unit DensityCover6407.lean
section UnitOfDensityCover6407
set_option Elab.async false

-- merged module WeightedRowFive
section Merged_WeightedRowFive
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryRowFive
open BinaryWeightedMultiplicity B6402LinearCertificate B6402PriceRows
open B6407T4Rows B6407IntFarkas
set_option autoImplicit false
set_option maxHeartbeats 2000000
deriving instance DecidableEq for B6402LinearCertificate.Row

def normalize (t : ℚ) (r : SparseRow) : Row :=
  ⟨r.entries.map (fun e => (e.1,t*(e.2:ℚ)/8388608)),t*(r.rhsNum:ℚ)/(r.rhsDen:ℚ)⟩
def nativeRows := buildT4ARows (.p0 true false false false) 5242874 1048575 28 5 1 100 3 100
def base : Array Row := (nativeRows.1.map (normalize 1)) ++
  ((nativeRows.2.toList.flatMap fun r => [normalize 1 r,normalize (-1) r]).toArray)

def slab (lo hi : ℚ) : Array Row := base ++ #[⟨[(4,1)],0⟩,⟨[(22,-1)],-lo⟩,⟨[(22,1)],hi⟩]

theorem slab_valid (x : Fin 23 → ℚ) (lo hi : ℚ)
    (base_rows : ∀ r∈base.toList,lhs r x≤ r.bound) (excess : x 4=0)
    (hlo : lo≤ x 22) (hhi : x 22≤ hi) : ∀ r∈(slab lo hi).toList,lhs r x≤ r.bound := by
  intro r hr
  simp only [slab,Array.toList_append,List.mem_append] at hr
  rcases hr with h|h
  · exact base_rows r h
  · change r∈[_,_,_] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> rw [row_lhs] <;> norm_num [excess] <;> linarith

def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket,soundTicket t q=true ∧
  t.plan.lo≤ x 22 ∧ x 22≤ t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤ x i) →
  (∀ r∈base.toList,lhs r x≤ r.bound) → x 4=0 → l≤ x 22 → x 22≤ u → Funded q x

theorem join {q : ℕ} {l pivot u : ℚ} (left : Covers q l pivot) (right : Covers q pivot u) : Covers q l u := by
  intro x nn rows zero low high
  rcases le_total (x 22) pivot with middle|middle
  · exact left x nn rows zero low middle
  · exact right x nn rows zero middle high

theorem funded_leaf (t : Ticket) (q : ℕ) (valid : soundTicket t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers q t.plan.lo t.plan.hi := by
  intro x nn rows zero low high
  have supplied := slab_valid x t.plan.lo t.plan.hi rows zero low high
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩


end ProximityPrize.SubmissionBinaryLower.BinaryRowFive

end Merged_WeightedRowFive

-- merged module LargeGapCover
section Merged_LargeGapCover
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open BinaryWeightedMultiplicity B6402LinearCertificate B6402PriceRows
open B6402EndpointBudget

set_option autoImplicit false

def profileBase : Array Row := #[
  ⟨[(0,-1),(5,1)],0⟩, ⟨[(1,-1),(6,1)],0⟩, ⟨[(2,-1),(7,1)],0⟩, ⟨[(3,-1),(8,1)],0⟩,
  ⟨[(5,-1),(6,-1),(7,-1),(8,-1)],-1482269/2097152⟩,
  ⟨[(5,-1),(6,1),(7,3),(8,5),(22,-1048575/2097152)],-1069546/2097152⟩,
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩, ⟨[(0,-1),(1,-1),(2,-1),(3,-1)],-1⟩]


def slab (lo hi : ℚ) : Array Row :=
  profileBase ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩]



def maxGap (p : Plan) : ℕ := p.WFhi - 1048574 + 2097152


def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketFor (maxGap t.plan) t q=true ∧
  t.plan.lo≤ x 22 ∧ x 22≤ t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤ x i) →
  (∀ r∈profileBase.toList,lhs r x≤ r.bound) → l≤ x 22 → x 22≤ u → Funded q x

theorem join {q : ℕ} {l pivot u : ℚ} (left : Covers q l pivot) (right : Covers q pivot u) :
    Covers q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf (t : Ticket) (q : ℕ) (valid : soundTicketFor (maxGap t.plan) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤ r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩












end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

end Merged_LargeGapCover

-- merged module LargeGapLabels
section Merged_LargeGapLabels
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open BinaryWeightedMultiplicity B6402OrderProfile B6402ResidualGap B6402MixedDegree
open B6402LinearCertificate B6402PriceRows
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def fittedCount (k : I → ℕ) (S : Finset I) (j : ℕ) : ℕ :=
  (S.filter fun i => min (k i) 3=j).card

theorem weighted_partition (k : I → ℕ) (S : Finset I) (v : ℕ → ℤ) :
    (∑ i∈S, v (min (k i) 3)) =
      (fittedCount k S 0:ℤ)*v 0+(fittedCount k S 1:ℤ)*v 1+
      (fittedCount k S 2:ℤ)*v 2+(fittedCount k S 3:ℤ)*v 3 := by
  have atom (j : ℕ) : (∑ i∈S, if min (k i) 3=j then v j else 0) =
      (fittedCount k S j:ℤ)*v j := by
    rw [←Finset.sum_filter]
    simp [fittedCount]
  rw [←atom 0,←atom 1,←atom 2,←atom 3,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : min (k i) 3=0 ∨ min (k i) 3=1 ∨ min (k i) 3=2 ∨ min (k i) 3=3 := by
    have := min_le_right (k i) 3
    omega
  rcases h with h | h | h | h <;> simp [h]

theorem index_card : Fintype.card I=N := by
  rw [BinaryIRSProfile.card_index]
  rfl

def profileOf (sites fitted : ℕ → ℕ) (W : ℕ) (j : Fin 23) : ℚ :=
  if j.val < 4 then (sites j.val:ℚ)/N
  else if 5 ≤ j.val ∧ j.val ≤ 8 then (fitted (j.val-5):ℚ)/N
  else if j.val = 22 then (W:ℚ)/wY else 0

noncomputable def profile (k : I → ℕ) (S : Finset I) (W : ℕ) : Fin 23 → ℚ :=
  profileOf (count k) (fittedCount k S) W



end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

end Merged_LargeGapLabels

-- merged module DensityCover6407
section Merged_DensityCover6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Density
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6402OrderProfile B6402ResidualGap B6402LinearCertificate B6402PriceRows
open BinaryWeightedMultiplicity
open BinaryLargeGap (fittedCount profile profileOf weighted_partition index_card)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 800000

local notation "I" => BinaryIRSProfile.Index

noncomputable def density (k : I → ℕ) (U : Finset I) : ℤ :=
  (fittedCount k U 1:ℤ)+2*fittedCount k U 2+4*fittedCount k U 3+count k 2+2*count k 3


/-- The four rows actually used by the four endpoint duals. -/
def source : Array Row := #[
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩,
  ⟨[(22,1)],28/5⟩,
  ⟨[(5,1),(6,-1),(7,-3),(8,-5),(22,1048575/2097152)],1069545/2097152⟩,
  ⟨[(6,1),(7,2),(8,4),(2,1),(3,2),(22,-2097150/2097152)],-6291448/2097152⟩]



structure Suitable (q : ℕ) (t : Ticket) : Prop where
  sound : soundTicketFor 20971 t q=true
  uniform : t.d=0
  degree : t.B≤1314
  fieldRoom : t.plan.cap<2^192
  lo : t.plan.lo=5242874/1048575
  hi : t.plan.hi=28/5

def Funded (q : ℕ) : Prop :=
  ∃ (t : Ticket) (lw uw : Weights), Suitable q t ∧
    certifies 23 source lw (target t.plan t.d (5*q)) true=true ∧
    certifies 23 source uw (target t.plan t.d ((1902:ℚ)+q)) true=true

end ProximityPrize.SubmissionBinaryLower.B6407Density

end Merged_DensityCover6407
end UnitOfDensityCover6407

-- Source unit RegularMissNative6407.lean
section UnitOfRegularMissNative6407
set_option Elab.async false

-- merged module RegularMissResultant6407
section Merged_RegularMissResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X

private def debit : Fin 7→ℕ := ![0,1,3,4,4,5,5]
private def credit : Fin 7→ℕ := ![3,4,4,5,4,5,5]


noncomputable def quartic {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  monomial 4 a+monomial 2 b+C c

noncomputable def cubic {R : Type*} [CommRing R] (d e f g : R) : R[X] :=
  monomial 3 d+monomial 2 e+monomial 1 f+C g





theorem padded_taylor {R : Type*} [CommRing R] (h g : R[X]) (p : R) (hd : h.natDegree=4)
    (gd : g.natDegree≤5) :
    (taylor p h).resultant (taylor p g) 4 5=h.resultant g 4 5 := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le gd
  have th : (taylor p h).natDegree=4 := (natDegree_taylor _ _).trans hd
  have tg : (taylor p g).natDegree=g.natDegree := natDegree_taylor _ _
  conv_lhs => arg 4; rw [e,←tg]
  conv_rhs => arg 4; rw [e]
  rw [resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
  have e1 : (taylor p h).coeff 4=h.coeff 4 := by
    calc
      _ = (taylor p h).leadingCoeff := by rw [←th,coeff_natDegree]
      _ = h.leadingCoeff := leadingCoeff_taylor _ _
      _ = _ := by rw [←coeff_natDegree,hd]
  rw [e1]
  have commute := resultant_taylor h g p
  rw [natDegree_taylor,natDegree_taylor,hd] at commute
  rw [tg,commute]




theorem count_orders {K I : Type*} [Field K] [DecidableEq I]
    (x : I↪K) (R : K[X]) (nz : R≠0) (sites hits : Finset I) (W : ℕ)
    (degree : R.natDegree≤7*W-19*1048575+3)
    (fit : ∀ i∈sites,i∈hits → (X-C (x i))^8∣R)
    (miss : ∀ i∈sites,i∉hits → (X-C (x i))^11∣R) :
    11*sites.card-3*(sites∩hits).card≤7*W-19*1048575+3 := by
  let e (i : I) := if i∈hits then 8 else 11
  have root (i : I) (hi : i∈sites) : (X-C (x i))^(e i)∣R := by
    by_cases h : i∈hits
    · simpa only [e,ite_eq_left h] using fit i hi h
    · simpa only [e,ite_eq_right h] using miss i hi h
  have total := (B6407Table4Common.sum_ord_le_natDegree_of_dvd sites x x.injective R nz e root).trans degree
  have sum : (∑ i∈sites,e i)=11*sites.card-3*(sites∩hits).card := by
    have e' (i : I) : e i=(if i∈hits then 8 else 0)+(if i∉hits then 11 else 0) := by
      by_cases h : i∈hits <;> simp [e,h]
    have es : sites.filter (·∈hits)=sites∩hits := by ext i; simp
    have ms : sites.filter (·∉hits)=sites\hits := by ext i; simp
    have ec : (∑ _i∈sites∩hits,(8:ℕ))=(sites∩hits).card*8 := by simp
    have mc : (∑ _i∈sites\hits,(11:ℕ))=(sites\hits).card*11 := by simp
    simp only [e',Finset.sum_add_distrib,←Finset.sum_filter,es,ms,ec,mc]
    have card := Finset.card_sdiff_add_card_inter sites hits
    omega
  rwa [sum] at total


end ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant

end Merged_RegularMissResultant6407

-- merged module RegularMissNative6407
section Merged_RegularMissNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6401KerD2 B6407Table4Common
open B6407RegularMissResultant
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X



private theorem quartic_shape (D : KerD45Data) : D.f1=quartic (D.gj 2) (D.gj 1) (D.gj 0) := by
  rw [D.f1_eq_sum,Fin.sum_univ_three,quartic]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.mul_zero,Nat.mul_one,
    pow_zero,mul_one,map_zero,←C_mul_X_pow_eq_monomial]
  ring



private theorem taylor_coeff_sum {R : Type*} [CommRing R] (p : R[X]) (x : R) (n k : ℕ)
    (d : p.natDegree< n) :
    (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)) := by
  nth_rw 1 [p.as_sum_range' n d]
  simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]


noncomputable def H (D : KerD45Data) : BiPoly K := taylor D.P D.f1
noncomputable def G (D : KerD45Data) : BiPoly K := taylor D.P (D.f0+C D.P.derivative*D.f1)
noncomputable def V (D : KerD45Data) : BiPoly K := (G D).divX
noncomputable def R (D : KerD45Data) : K[X] := (H D).resultant (V D) 4 3















private theorem fibre_coeff (p : BiPoly K) (x y : K) (j : ℕ) :
    (((shiftBi x y p).coeff j).coeff 0)=(taylor y (p.map (evalRingHom x))).coeff j := by
  have hom : (evalRingHom (0:K)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro p
    simp [eval_comp]
  have eq : (shiftBi x y p).map (evalRingHom 0)=taylor y (p.map (evalRingHom x)) := by
    unfold shiftBi
    rw [Polynomial.map_comp,map_map,hom]
    simp [taylor_apply,add_comm]
  have h := congrArg (fun g : K[X] => g.coeff j) eq
  simpa only [coeff_map,Polynomial.coe_evalRingHom,coeff_zero_eq_eval_zero] using h






private theorem derivative_four {p : K[X]} (x : K) (d : (X-C x)^4∣p) : (X-C x)^4∣p.derivative := by
  obtain ⟨v,hv⟩ := d
  rw [hv,derivative_mul,derivative_pow]
  have c4 : (4:K)=0 := by linear_combination 2*(CharP.cast_eq_zero K 2)
  rw [show ((4:ℕ):K)=0 from c4,Polynomial.C_0,zero_mul,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _







end ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative

end Merged_RegularMissNative6407
end UnitOfRegularMissNative6407

-- Source unit TerminalNativeResultant6407.lean
section UnitOfTerminalNativeResultant6407
set_option Elab.async false

-- merged module TerminalResultant6407
section Merged_TerminalResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

section Ring
variable {R : Type*} [CommRing R] 

/-- An even quartic in the ordinate. -/
noncomputable def quartic (a b c : R) : R[X] := C a*X^4+C b*X^2+C c

theorem quartic_degree (a b c : R) : (quartic a b c).natDegree≤4 := by
  unfold quartic
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_C_mul_X_pow_le a 4) ((natDegree_C_mul_X_pow_le b 2).trans (by decide))
  · simp

private def block (a b c A B D : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![D,0,c,0],![B,D,b,c],![A,B,a,b],![0,A,0,a]]

private def order8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
  invFun i := if i.val % 2 = 0 then Sum.inl ⟨i.val/2,by omega⟩
    else Sum.inr ⟨i.val/2,by omega⟩
  left_inv := by rintro (i|i) <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private theorem block_exact (a b c A B D : R) :
    Matrix.reindex order8.symm order8.symm
      (Polynomial.sylvester (quartic a b c) (quartic A B D) 4 4)=
      Matrix.fromBlocks (block a b c A B D) 0 0 (block a b c A B D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks,order8,
      Polynomial.sylvester,Fin.addCases,block,quartic,Matrix.of_apply,coeff_C_mul_X_pow,
      coeff_add,coeff_C,Set.mem_Icc]

variable [CharP R 2]

private theorem block_det (a b c A B D : R) :
    (block a b c A B D).det=(a*D+c*A)^2+(a*B+b*A)*(b*D+c*B) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,block,Matrix.of_apply,
    show Fin.succAbove (2:Fin 4) (2:Fin 3)=3 by decide]
  have htwo : (2:R)=0 := CharP.cast_eq_zero R 2
  linear_combination -htwo*(a*b*B*D+2*a*c*A*D+b*c*A*B)

theorem even_quartic_resultant (a b c A B D : R) :
    resultant (quartic a b c) (quartic A B D) 4 4=
      ((a*D+c*A)^2+(a*B+b*A)*(b*D+c*B))^2 := by
  rw [resultant,←Matrix.det_reindex_self order8.symm,block_exact,
    Matrix.det_fromBlocks_zero₂₁,block_det]
  ring


end Ring

theorem quartic_X_factor {R : Type*} [CommRing R] [Nontrivial R] (h v : R[X])
    (hd : h.natDegree≤4) (vd : v.natDegree≤4) :
    h.resultant (X*v) 4 5=(h.coeff 0)*(h.resultant v 4 4) := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le vd
  have dx : (X*v).natDegree≤1+v.natDegree := natDegree_mul_le.trans (by simp)
  have hg := resultant_mul_right h (Polynomial.X : R[X]) v 4 hd
  simp only [natDegree_X] at hg
  have hx : h.resultant Polynomial.X 4 1=h.coeff 0 := by
    calc
      _ = h.resultant ((Polynomial.X : R[X])^(1:ℕ)) 4 1 := by rw [pow_one]
      _ = (-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ) := resultant_X_pow_right h 4 1 hd
      _ = _ := by ring
  rw [hx] at hg
  calc
    _ = (h.coeff 4)^l*h.resultant (X*v) 4 (1+v.natDegree) := by
      have num : (5:ℕ)=(1+v.natDegree)+l := by omega
      conv_lhs => arg 4; rw [num]
      exact resultant_add_right_deg _ _ _ _ _ dx
    _ = _ := by
      have pad : h.resultant v 4 4=(h.coeff 4)^l*h.resultant v 4 v.natDegree := by
        conv_lhs => arg 4; rw [e]
        exact resultant_add_right_deg _ _ _ _ l le_rfl
      rw [pad,hg]
      ring

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

omit [IsDomain R] in
private theorem shifted_quartic (a b c v : R) :
    taylor v (quartic a b c)=quartic a b (c+b*v^2+a*v^4) := by
  have f4 : (X+C v : R[X])^4=X^4+(C v)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  unfold quartic
  simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
  rw [f4,add_pow_char _ _ 2]
  simp only [←map_pow,map_mul]
  ring

omit [IsDomain R] [CharP R 2] in
private theorem quartic_degree_eq (a b c : R) (an : a≠0) : (quartic a b c).natDegree=4 := by
  apply le_antisymm (quartic_degree _ _ _)
  apply le_natDegree_of_ne_zero
  simpa [quartic,coeff_C_mul_X_pow,coeff_add,coeff_C] using an

/-- Padded resultant of the contact row after expressing its ordinate shift.
The coefficient relations permit any derivative operation with the stated product identities. -/
theorem contact_resultant (a b c A B D v w p q r M k : R)
    (an : a≠0)
    (pa : a*D+c*A=p^2) (qb : a*B+b*A=q^2) (rc : b*D+c*B=r^2)
    (keq : p^2+q*r=M^2*k) :
    let h := quartic a b c
    let g := quartic A B D
    let f := (X+C v)*g+C w*h
    h.resultant f 4 5=(c+b*v^2+a*v^4)*M^8*k^4 := by
  dsimp only
  let h := quartic a b c
  let g := quartic A B D
  let f := (X+C v)*g+C w*h
  change h.resultant f 4 5=_
  have hD : h.natDegree=4 := quartic_degree_eq _ _ _ an
  have fd : f.natDegree≤5 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C v).le (quartic_degree _ _ _))
    · exact natDegree_mul_le.trans (by rw [natDegree_C,hD]; decide)
  let d := c+b*v^2+a*v^4
  let E := D+B*v^2+A*v^4
  let h1 := quartic a b d
  let g1 := quartic A B E
  have f1 : taylor v f=X*g1+C w*h1 := by
    have dv : (C v+C v:R[X])=0 := CharTwo.add_self_eq_zero _
    unfold f
    simp only [map_add,taylor_mul,taylor_X,taylor_C,add_assoc,dv,add_zero, h,g,
      shifted_quartic,h1,g1,d,E]
  have clean : h1.resultant (X*g1+C w*h1) 4 5=h1.resultant (X*g1) 4 5 := by
    rw [mul_comm (C w) h1]
    exact resultant_add_mul_right h1 _ (C w) 4 5 (by rw [natDegree_C]; decide) (quartic_degree _ _ _)
  have transform : h.resultant f 4 5=h1.resultant (X*g1) 4 5 := by
    rw [←B6407RegularMissResultant.padded_taylor h f v hD fd,f1]
    change (taylor v (quartic a b c)).resultant _ _ _=_
    rw [shifted_quartic]
    exact clean
  rw [transform,quartic_X_factor _ _ (quartic_degree _ _ _) (quartic_degree _ _ _)]
  have zeroCoeff : h1.coeff 0=d := by simp [h1,quartic,coeff_C]
  rw [zeroCoeff,show h1.resultant g1 4 4=_ from even_quartic_resultant _ _ _ _ _ _]
  have p' : a*E+d*A=p^2+q^2*v^2 := by
    unfold E d
    linear_combination pa+v^2*qb+CharTwo.add_self_eq_zero (a*A*v^4)
  have r' : b*E+d*B=r^2+q^2*v^4 := by
    unfold E d
    linear_combination rc+v^4*qb+CharTwo.add_self_eq_zero (b*B*v^2)
  rw [p',r',qb]
  have e : (p^2+q^2*v^2)^2+q^2*(r^2+q^2*v^4)=(p^2+q*r)^2 := by
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    linear_combination CharTwo.add_self_eq_zero (q^4*v^4)
  rw [e,keq]
  ring

end Domain

section Field
variable {K : Type*} [Field K] [CharP K 2]



end Field


open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open B6407ExteriorNative B6407ExteriorHasse
local notation "K" => BinaryIRSProfile.Field





end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

end Merged_TerminalResultant6407

-- merged module TerminalNativeResultant6407
section Merged_TerminalNativeResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

noncomputable abbrev planeMap : K[X] →+* E := algebraMap K[X] E

noncomputable abbrev planeValue {D : KerD45Data} (S : KerD45Syzygy D) : E :=
  planeMap S.R/planeMap (S.p.comp (X^2))

noncomputable abbrev planeDerivative {D : KerD45Data} (S : KerD45Syzygy D) : E :=
  planeMap S.R.derivative/planeMap (S.p.comp (X^2))

private theorem quotient_coefficient {F : Type*} [Field F] (d r rp a ap p : F)
    (dn : d≠0) (line : ap*r+a*rp=d*p) :
    p=ap*(r/d)+a*(rp/d) := by
  field_simp
  linear_combination -line

theorem mapped_native_contact_forms {D : KerD45Data} (S : KerD45Syzygy D) :
    D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)) ∧
    D.f0.map planeMap=(X+C (planeValue S))*
        quartic (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative)
          (planeMap (D.gj 0).derivative)+C (planeDerivative S)*(D.f1.map planeMap) := by
  have form : D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)) := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [quartic]
    ring
  have δn : S.p.comp (X^2)≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have dn : planeMap (S.p.comp (X^2))≠0 := fun h =>
    δn ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
  have pj (j : Fin 3) : planeMap ((D.Pj j).comp (X^2))=
      planeMap (D.gj j).derivative*planeValue S+planeMap (D.gj j)*planeDerivative S := by
    have e := congrArg planeMap (syzygy_derivative S j)
    rw [derivative_mul,map_add,map_mul,map_mul,map_mul] at e
    exact quotient_coefficient _ _ _ _ _ _ dn e
  refine ⟨form,?_⟩
  rw [form,D.f0_eq_sum,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,pj,←gj_derivative,quartic,
    map_add,map_mul]
  norm_num
  ring

private theorem mapped_resultant_of_forms {F : Type*} [Field F] [CharP F 2]
    (h f : F[X]) (a b c a' b' c' v vd p q r M k : F)
    (hf : h=quartic a b c) (ff : f=(X+C v)*quartic a' b' c'+C vd*h)
    (an : a≠0) (pa : a*c'+c*a'=p^2) (qb : a*b'+b*a'=q^2) (rc : b*c'+c*b'=r^2)
    (keq : p^2+q*r=M^2*k) :
    resultant f h 5 4=(h.eval v)*M^8*k^4 := by
  rw [resultant_comm,show (5*4:ℕ)=20 by decide,show (-1:F)^20=1 by ring,one_mul,ff,hf]
  rw [contact_resultant a b c a' b' c' v vd p q r M k an pa qb rc keq]
  simp only [quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem mapped_native_resultant {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k : E)
    (pa : planeMap (D.gj 2*D.gj 0).derivative=p^2)
    (qb : planeMap (D.gj 2*D.gj 1).derivative=q^2)
    (rc : planeMap (D.gj 1*D.gj 0).derivative=r^2)
    (keq : p^2+q*r=M^2*k) :
    planeMap D.ResY=((D.f1.map planeMap).eval (planeValue S))*M^8*k^4 := by
  obtain ⟨h,f⟩ := mapped_native_contact_forms S
  have an : planeMap (D.gj 2)≠0 := fun z =>
    D.g2_ne_zero ((IsFractionRing.injective K[X] E) (z.trans (map_zero planeMap).symm))
  have ap (u v : K[X]) : planeMap (u*v).derivative=
      planeMap u*planeMap v.derivative+planeMap v*planeMap u.derivative := by
    rw [derivative_mul,map_add,map_mul,map_mul]
    ring
  rw [ap] at pa qb rc
  have e := mapped_resultant_of_forms (D.f1.map planeMap) (D.f0.map planeMap)
    (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
    (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative) (planeMap (D.gj 0).derivative)
    (planeValue S) (planeDerivative S) p q r M k h f an pa qb rc keq
  unfold KerD45Data.ResY
  rw [←resultant_map_map]
  exact e

theorem mapped_native_terminal_factorization {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k lam U T₁ : E)
    (pa : planeMap (D.gj 2*D.gj 0).derivative=p^2)
    (qb : planeMap (D.gj 2*D.gj 1).derivative=q^2)
    (rc : planeMap (D.gj 1*D.gj 0).derivative=r^2)
    (keq : p^2+q*r=M^2*k)
    (van : (D.f1.map planeMap).eval (planeValue S)=lam*planeMap (D.gj 2)*M^3*U*T₁^4) :
    planeMap D.ResY=lam*M^11*planeMap (D.gj 2)*U*(k*T₁)^4 := by
  rw [mapped_native_resultant S p q r M k pa qb rc keq,van]
  ring


end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant

end Merged_TerminalNativeResultant6407
end UnitOfTerminalNativeResultant6407

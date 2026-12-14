import ProximityPrize.SubmissionBinaryLower.PriceRows
import ProximityPrize.SubmissionBinaryLower.RectCover
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6402T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407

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

private theorem singleton {n : ℕ} (x : Fin n → ℚ) (i : ℕ) (hi : i<n) (a : ℚ) :
    (∑ t : Fin n,(if i=t.val then a else 0)*x t)=a*x ⟨i,hi⟩ := by
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
  · simp
  · intro j _ h
    have ne : i≠j.val := fun hz => h (Fin.ext hz.symm)
    simp [ne]
  · simp

private theorem value_one {n : ℕ} (x : Fin n → ℚ) (i : ℕ) (a b : ℚ) (hi : i<n) :
    lhs (one i a b) x=a*x ⟨i,hi⟩ := by
  simpa only [lhs,dot,one,coeff,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using singleton x i hi a

private theorem value_two {n : ℕ} (x : Fin n → ℚ) (i j : ℕ) (a b c : ℚ) (hi : i<n) (hj : j<n) :
    lhs (two i j a b c) x=a*x ⟨i,hi⟩+b*x ⟨j,hj⟩ := by
  simp only [lhs,dot,two,coeff,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    add_mul,Finset.sum_add_distrib,singleton x i hi,singleton x j hj]

def extra (n : ℕ) (b : Box) : List Row :=
  [two 2 n (-1) 1 0, two (n-1) n (-1048575) 2097152 (1-5*1048575),
   one 2 (-1) (-b.p.lo),one 2 1 b.p.hi,one (n-1) (-1) (-b.c.lo),one (n-1) 1 b.c.hi,
   one n (-1) (-b.v.lo),one n 1 b.v.hi]

def cell (ub eq : Array SparseRow) (n : ℕ) (b : Box) := baseRows ub eq ++ (extra n b).toArray

theorem sat {n : ℕ} (big : 2<n) (x : Fin n → ℚ) (v : ℚ) (b : Box)
    (inside : Contains b (x ⟨2,big⟩) (x ⟨n-1,by omega⟩) v)
    (order : v≤x ⟨2,big⟩) (degree : 2097152*v≤(x ⟨n-1,by omega⟩-5)*1048575+1) :
    ∀ r∈extra n b,lhs r (extend x v)≤r.bound := by
  have h2 : 2<n+1 := by omega
  have hlast : n-1<n := by omega
  have hlast' : n-1<n+1 := by omega
  have hn : n<n+1 := by omega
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

theorem cell_sound {n : ℕ} (big : 2<n) (x : Fin n → ℚ) (v : ℚ) (b : Box)
    (ub eq : Array SparseRow) (hu : ∀ r∈ub.toList,B6402Table4Common.RowValid n r ∧ B6402Table4Common.RowSatLe x r)
    (he : ∀ r∈eq.toList,B6402Table4Common.RowValid n r ∧ B6402Table4Common.RowSatEq x r)
    (inside : Contains b (x ⟨2,big⟩) (x ⟨n-1,by omega⟩) v)
    (order : v≤x ⟨2,big⟩) (degree : 2097152*v≤(x ⟨n-1,by omega⟩-5)*1048575+1) :
    ∀ r∈(cell ub eq n b).toList,lhs r (extend x v)≤r.bound := by
  intro r hr
  simp only [cell,Array.toList_append,List.toList_toArray,List.mem_append] at hr
  exact hr.elim (baseRows_sound x v ub eq hu he r) (sat big x v b inside order degree r)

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

theorem objective {n : ℕ} (hn : 5≤n) (p : Plan) (h : ℚ) (x : Fin n → ℚ) (v : ℚ) :
    B6402LinearCertificate.lhs ((values p h).row n) (extend x v)=
      B6402EndpointBudget.lhs p h (x ⟨0,by omega⟩) (x ⟨1,by omega⟩) (x ⟨2,by omega⟩) (x ⟨3,by omega⟩)
        (x ⟨4,by omega⟩) (x ⟨n-1,by omega⟩) v := by
  rw [row_lhs]
  have h0 : 0<n := by omega
  have h1 : 1<n := by omega
  have h2 : 2<n := by omega
  have h3 : 3<n := by omega
  have h4 : 4<n := by omega
  have he : n-1<n := by omega
  have outer : ∀ k<n,k<n+1 := by omega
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

theorem target_formula (p : Plan) (d : ℕ) (h : ℚ) (x : Fin 23 → ℚ) :
    holds p d h x ↔
      let t := (p.cap:ℚ)-p.s*h
      let f k := weightedCost p d k t h/((p.m:ℚ)*p.m)
      x 0*f 0+x 1*f 1+x 2*f 2+x 3*f 3-x 22*(slope p*(t+1))<B6402EndpointBudget.rhs p h := by
  rw [holds,row_lhs]; simp [target]; constructor <;> intro h <;> linarith only [h]

theorem interpolate_height (p : Plan) (d : ℕ) (h l u : ℚ) (x : Fin 23 → ℚ)
    (hl : l≤h) (hu : h≤u) (L : holds p d l x) (U : holds p d u x) : holds p d h x := by
  rw [target_formula] at L U ⊢
  dsimp only at L U ⊢
  by_cases eq : l=u
  · have e : h=l := by linarith
    exact e ▸ L
  let t := (h-l)/(u-l)
  have pos : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) eq)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hl) pos.le
  have ht' : t≤1 := (div_le_one pos).mpr (by linarith)
  have e : h=(1-t)*l+t*u := by dsimp [t]; field_simp; ring
  let gain (v : ℚ) := let j := (p.cap:ℚ)-p.s*v
    let g i := weightedCost p d i j v/((p.m:ℚ)*p.m)
    B6402EndpointBudget.rhs p v-(x 0*g 0+x 1*g 1+x 2*g 2+x 3*g 3-x 22*(slope p*(j+1)))
  have aff : gain h=(1-t)*gain l+t*gain u := by
    rw [e]; unfold gain B6402EndpointBudget.rhs weightedCost; ring
  have al : 0<gain l := sub_pos.mpr L
  have au : 0<gain u := sub_pos.mpr U
  apply sub_pos.mp
  change 0<gain h
  rw [aff]
  by_cases z : t=0
  · simpa [z] using al
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') al.le)
      (mul_pos (lt_of_le_of_ne ht (Ne.symm z)) au)

private theorem by_count {I : Type*} [Fintype I] (k : I → ℕ) (hk : ∀ i,k i≤3) (f : ℕ → ℤ) :
    (∑ i,f (k i))=(count k 0:ℤ)*f 0+(count k 1:ℤ)*f 1+(count k 2:ℤ)*f 2+(count k 3:ℤ)*f 3 := by
  classical
  have each i : f (k i)= (if min (k i) 3=0 then f 0 else 0)+(if min (k i) 3=1 then f 1 else 0)+
      (if min (k i) 3=2 then f 2 else 0)+(if min (k i) 3=3 then f 3 else 0) := by
    have := hk i
    rcases (show k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 by omega) with e|e|e|e <;> simp [e]
  simp only [each,Finset.sum_add_distrib]
  simp [count,←Finset.sum_filter]

private theorem scale_cost (n m : ℚ) (hn : 0<n) (hm : 0<m)
    (a b c e f g i j tilt x l v K extra : ℚ)
    (h : a/n*(f/m)+b/n*(g/m)+c/n*(i/m)+e/n*(j/m)-x*(tilt*K)<(v-tilt*l)*K+extra/(n*m)) :
    a*f+b*g+c*i+e*j < (v+tilt*(x-l))*(n*m)*K+extra := by
  have hp := mul_pos (sub_pos.mpr h) (mul_pos hn hm)
  have eq : ((v-tilt*l)*K+extra/(n*m)-(a/n*(f/m)+b/n*(g/m)+c/n*(i/m)+e/n*(j/m)-x*(tilt*K)))*(n*m)
      =(v+tilt*(x-l))*(n*m)*K+extra-(a*f+b*g+c*i+e*j) := by field_simp; ring
  exact sub_pos.mp (eq ▸ hp)

theorem weighted_paid {I : Type*} [Fintype I] (p : Plan) (d WF H T : ℕ)
    (k : I → ℕ) (hk : ∀ i,k i≤3) (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count k j:ℚ)/N)
    (hm : 0<p.m) (cap : T+p.s*H=p.cap) (ht : H≤T) (hw : WF≤p.W) (hhi : WF≤p.WFhi)
    (lower : p.lo≤x 22) (upper : x 22≤p.hi) (proper : p.lo<p.hi) (coord : x 22*wY≤WF)
    (ok : holds p d H x) :
    (∑ i,fee (mult p.m d (k i)) p.s p.q T H (k i)) <
      sourceSize wY p.W p.s p.q T-sourceSize wY (p.W-WF) (p.s-1) p.q (T-H) := by
  let f j := fee (mult p.m d j) p.s p.q T H j
  have hsum := by_count k hk f
  have natcost (j : ℕ) : weightedCost p d j T H=(f j:ℚ) := by
    dsimp [weightedCost,f]; rw [fee_formula _ _ _ _ _ _ ht]; push_cast; rfl
  have tt : (p.cap:ℚ)-p.s*H=T := by
    have he : (T:ℚ)+p.s*H=p.cap := by exact_mod_cast cap
    linarith only [he]
  have nn : (0:ℚ)<N := by decide
  have mm : (0:ℚ)<p.m := by exact_mod_cast hm
  have c0 : x 0=(count k 0:ℚ)/N := counts 0
  have c1 : x 1=(count k 1:ℚ)/N := counts 1
  have c2 : x 2=(count k 2:ℚ)/N := counts 2
  have c3 : x 3=(count k 3:ℚ)/N := counts 3
  rw [target_formula] at ok
  dsimp only at ok c0 c1 c2 c3
  unfold B6402EndpointBudget.rhs at ok
  dsimp only at ok
  rw [tt,natcost,natcost,natcost,natcost,c0,c1,c2,c3] at ok
  have hs := scale_cost N ((p.m:ℚ)*p.m) nn (mul_pos mm mm) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa only [mul_assoc] using ok)
  have gap := gap_from_endpoints p.W WF p.m p.s hm hw p.lo p.hi (x 22) lower upper proper coord
  have src := source_budget wY p.W WF p.WFhi p.s p.q T H (by decide) ht hhi _ gap
  unfold secant at src
  dsimp only at src
  unfold B6402EndpointBudget.slope at hs
  change (∑ i,f (k i))<_
  rw [hsum]
  apply (Int.cast_lt (R:=ℚ)).mp
  push_cast
  nlinarith only [hs,src]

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
    have hq : 1≤q₀ := by omega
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
    have hprice : k*H+c≤cap*den := by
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
  decide (p.q=q ∧ 0<p.m ∧ t.d≤p.m ∧ 1≤p.s ∧ p.lo<p.hi ∧ p.hi*wY≤p.WFhi ∧
    p.WFhi≤p.W ∧ p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap ∧
    (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) ∧
    p.W+p.s*(p.WFhi-(wY-1))≤t.WP ∧ t.WP/wY≤t.B ∧ p.s*gapHi≤t.D) &&
  Binary6407NativeCaps.allowance (p.m-t.d) t.B t.WP t.D q p.cap budget t.witness

def soundTicketFor (gapHi : ℕ) (t : Ticket) (q : ℕ) : Bool :=
  soundTicketBand 20972 gapHi (slotBudget q) t q

def soundTicket := soundTicketFor 62914

theorem labels_of_ticket_band (gapLo gapHi budget : ℕ) {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicketBand gapLo gapHi budget t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,(gapLo:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤gapHi) :
    S.card≤budget := by
  classical
  simp only [soundTicketBand,Bool.and_eq_true,decide_eq_true_eq] at ticket
  obtain ⟨⟨qe,pm,dm,ps,span,wcap,wW,cap,load,wp,Bcap,dcap⟩,native⟩ := ticket
  let p := t.plan
  change t.d≤p.m at dm
  let T := p.cap-p.s*H
  have wf : f.WF≤p.WFhi := by
    have e := (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg wY)).trans wcap
    rw [cval] at e
    exact_mod_cast e
  have hSH := Nat.mul_le_mul_left p.s highH
  have hwmax : q*(p.W/(wY-1))≤q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)) := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hlmax := Nat.mul_le_mul_left q (le_max_right (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)))
  change p.s*(1902+q)+(1902+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap at cap
  have tcap : T+p.s*H=p.cap := by dsimp [T]; omega
  have ht : H≤T := by omega
  have gc : q*(p.W/(wY-1))≤T-H+1 := by omega
  have lc i : q*(p.s+2*mult p.m t.d (f.k i))≤T-H+1 := by
    have e : mult p.m t.d (f.k i)≤p.m+2*t.d := by
      unfold mult
      have := Nat.mul_le_mul_right t.d (show 3-min (f.k i) 3≤3 by omega)
      omega
    have le := Nat.mul_le_mul_left q (by omega : p.s+2*mult p.m t.d (f.k i)≤p.s+2*(p.m+2*t.d))
    omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have actual := interpolate_height p t.d H (5*q) (1902+q) x (by exact_mod_cast lowH) (by exact_mod_cast highH) L U
  have paid := weighted_paid p t.d f.WF H T f.k hk x counts pm tcap ht (wf.trans wW) wf low high span cval.le actual
  have weightLoad : (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) := by
    have sub : (f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)≤(p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ) := by omega
    exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left sub (Int.natCast_nonneg t.d)) _)
  rw [show p.q=q from qe] at paid
  obtain ⟨G,proper,gW,gT,line,each⟩ := resultant_for_slot (by decide : 1<wY) ps ht dm
    BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k
    f.fc f.F f.eq f.fw height f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd gc lc paid
    ((f.WF:ℤ)-(wY-1:ℕ)) (gapLo:ℤ) gapHi weightLoad
  let R := resultant f.F G 1 p.s
  have original := weightedSupportDegree_resultant_le f.F G wY f.WF p.W 1 p.s f.fw.le gW (by simpa using f.lower)
  have before : weightedSupportDegree R wY≤p.W+p.s*(f.WF-(wY-1)) := by simpa [R] using original
  have room : weightedSupportDegree R wY≤t.WP :=
    before.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right wf _)) _).trans wp)
  have rb : R.natDegree≤t.B := by
    have e := coeffWeight_le_of_ne R wY R.natDegree (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
    apply le_trans _ Bcap
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm R.natDegree]; omega
  have seedcap j a : ((R.coeff j).coeff a).natDegree≤p.cap := by
    by_cases zero : (R.coeff j).coeff a=0
    · simp [zero]
    have ne := coeff_natDegree (p:=(R.coeff j).coeff a)
    have hh := B6402RegularSystem.resultant_weight f.F G q H T p.s height.le gT a j ((R.coeff j).coeff a).natDegree
      (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree≠0; rw [ne]; exact leadingCoeff_ne_zero.mpr zero)
    simp only [zero_mul,zero_add,one_mul] at hh
    omega
  have outputs z (hz : z∈S) := each z (P z) (Az z) (deg z hz) (atleast z hz)
    (fun i h => by simpa only [B6407HybridP64.eval_linePow] using (agree z hz i).mp h) (onF z hz) (lower z hz) (upper z hz)
  apply (Nat.cast_le (α:=ℚ)).mp
  apply B6407CapSound.priced_labels u₀ u₁ (p.m-t.d) t.B p.cap t.WP t.D q budget t.witness hq native R proper
    room rb seedcap S P Az deg (fun z hz => (outputs z hz).1) atleast agree bad
  intro z hz
  have hh := (outputs z hz).2
  have be := Int.ofNat_le.mpr before
  push_cast [Nat.cast_sub f.lower] at be
  have hd := Int.ofNat_le.mpr dcap
  push_cast at hd
  change (weightedSupportDegree R wY:ℤ) - _ + _ ≤ _
  nlinarith only [hh,be,hd]

theorem labels_of_ticket_for (gapHi : ℕ) {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicketFor gapHi t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,20972≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤gapHi) :
    S.card≤slotBudget q :=
  labels_of_ticket_band 20972 gapHi (slotBudget q) hq f x counts cval H height lowH highH t ticket
    low high L U S P Az deg atleast agree onF bad lower upper

theorem labels_of_ticket {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicket t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,20972≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤62914) :
    S.card≤slotBudget q :=
  labels_of_ticket_for 62914 hq f x counts cval H height lowH highH t ticket low high L U S P Az
    deg atleast agree onF bad lower upper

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
    (base_rows : ∀ r∈base.toList,lhs r x≤r.bound) (excess : x 4=0)
    (hlo : lo≤x 22) (hhi : x 22≤hi) : ∀ r∈(slab lo hi).toList,lhs r x≤r.bound := by
  intro r hr
  simp only [slab,Array.toList_append,List.mem_append] at hr
  rcases hr with h|h
  · exact base_rows r h
  · change r∈[_,_,_] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> rw [row_lhs] <;> norm_num [excess] <;> linarith

def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket,soundTicket t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈base.toList,lhs r x≤r.bound) → x 4=0 → l≤x 22 → x 22≤u → Funded q x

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

theorem checked_as (src : Array Row) (ws : Weights) {actual literal : Row} (eq : actual=literal)
    (proof : certifies 23 src ws literal true=true) : certifies 23 src ws actual true=true := eq ▸ proof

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

def profileBase2 : Array Row := #[
  ⟨[(0,-1),(5,1)],0⟩, ⟨[(1,-1),(6,1)],0⟩, ⟨[(2,-1),(7,1)],0⟩, ⟨[(3,-1),(8,1)],0⟩,
  ⟨[(5,-1),(6,-1),(7,-1),(8,-1)],-1482269/2097152⟩,
  ⟨[(5,-1),(6,1),(7,3),(8,5),(22,-1048575/2097152)],-1075574/2097152⟩,
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩, ⟨[(0,-1),(1,-1),(2,-1),(3,-1)],-1⟩]

def slab (lo hi : ℚ) : Array Row :=
  profileBase ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩]

def slab1b (lo hi : ℚ) : Array Row :=
  profileBase ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩, ⟨[(0,-1),(1,-1)],-2/5⟩]

def slab2 (lo hi : ℚ) : Array Row :=
  profileBase2 ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩]

def maxGap (p : Plan) : ℕ := p.WFhi - 1048574 + 2097152

def band1Budget (q : ℕ) : ℕ := q * 1000000000000000000
def band2Budget (q : ℕ) : ℕ := q * 1100000000000000000

def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketFor (maxGap t.plan) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded q x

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
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Funded1 (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketBand 20972 26999 (band1Budget q) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers1a (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded1 q x

theorem join1a {q : ℕ} {l pivot u : ℚ} (left : Covers1a q l pivot) (right : Covers1a q pivot u) :
    Covers1a q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf1a (t : Ticket) (q : ℕ) (valid : soundTicketBand 20972 26999 (band1Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers1a q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Covers1b (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → 2/5≤x 0+x 1 → l≤x 22 → x 22≤u → Funded1 q x

theorem join1b {q : ℕ} {l pivot u : ℚ} (left : Covers1b q l pivot) (right : Covers1b q pivot u) :
    Covers1b q l u := by
  intro x nn rows dense low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows dense low middle
  · exact right x nn rows dense middle high

theorem funded_leaf1b (t : Ticket) (q : ℕ) (valid : soundTicketBand 20972 26999 (band1Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab1b t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab1b t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers1b q t.plan.lo t.plan.hi := by
  intro x nn rows dense low high
  have supplied (r : Row) (hr : r ∈ (slab1b t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab1b,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Funded2 (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketBand 27000 (maxGap t.plan) (band2Budget q) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers2 (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase2.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded2 q x

theorem join2 {q : ℕ} {l pivot u : ℚ} (left : Covers2 q l pivot) (right : Covers2 q pivot u) :
    Covers2 q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf2 (t : Ticket) (q : ℕ) (valid : soundTicketBand 27000 (maxGap t.plan) (band2Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab2 t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab2 t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers2 q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab2 t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab2,Array.toList_append,List.mem_append] at hr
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

theorem worst_gap (k : I → ℕ) (S : Finset I) (W : ℕ) (lo : wY-1≤W) :
    (W:ℤ)-(wY-1:ℕ)-∑ i∈S,charge (k i) ≤ (W-(wY-1)+N:ℕ) := by
  have each (i : I) (_ : i∈S) : (-1:ℤ)≤charge (k i) := by unfold charge; omega
  have sum := Finset.sum_le_sum each
  have card : S.card≤N := index_card ▸ Finset.card_le_univ S
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] at sum
  push_cast [Nat.cast_sub lo]
  omega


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

def Mild (k : I → ℕ) (U : Finset I) (WF : ℕ) : Prop :=
  density k U ≤ 2*(WF:ℤ)-6*wY+2

/-- The four rows actually used by the four endpoint duals. -/
def source : Array Row := #[
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩,
  ⟨[(22,1)],28/5⟩,
  ⟨[(5,1),(6,-1),(7,-3),(8,-5),(22,1048575/2097152)],1069545/2097152⟩,
  ⟨[(6,1),(7,2),(8,4),(2,1),(3,2),(22,-2097150/2097152)],-6291448/2097152⟩]

private theorem row_sound (s a : ℕ → ℕ) (W : ℕ)
    (mass : (2097152:ℚ)=(s 0:ℚ)+s 1+s 2+s 3)
    (bound : (W:ℚ)/1048575≤28/5)
    (gap : (W:ℚ)-1048574-(-(a 0:ℚ)+a 1+3*a 2+5*a 3)≤20971)
    (small : (a 1:ℚ)+2*a 2+4*a 3+s 2+2*s 3≤2*(W:ℚ)-6291448) :
    ∀ r∈source.toList,lhs r (profileOf s a W)≤r.bound := by
  intro r hr
  change r∈[_,_,_,_] at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    rw [row_lhs] <;> norm_num [profileOf,N,wY] <;> linarith only [mass,bound,gap,small]

theorem valid_rows (k : I → ℕ) (U : Finset I) (W : ℕ)
    (bound : (W:ℚ)/wY≤28/5) (mild : Mild k U W)
    (gap : (W:ℤ)-(wY-1:ℕ)-∑ i∈U,charge (k i)≤20971) :
    ∀ r∈source.toList,lhs r (profile k U W)≤r.bound := by
  have mass : (N:ℤ)=(count k 0:ℤ)+count k 1+count k 2+count k 3 := by
    have e := weighted_partition k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,index_card,nsmul_eq_mul,mul_one] at e
    exact e
  have sum : (∑ i∈U,charge (k i))=-(fittedCount k U 0:ℤ)+fittedCount k U 1+
      3*fittedCount k U 2+5*fittedCount k U 3 := by
    simpa [charge,mul_comm] using weighted_partition k U (fun j => 2*(j:ℤ)-1)
  rw [sum] at gap
  apply row_sound (count k) (fittedCount k U) W
  · change (2097152:ℤ)=_ at mass
    exact_mod_cast mass
  · exact bound
  · change _-1048574-_≤_ at gap
    exact_mod_cast gap
  · unfold Mild density at mild
    rw [show 2*(W:ℤ)-6*wY+2=2*(W:ℤ)-6291448 by norm_num [wY] <;> ring] at mild
    exact_mod_cast mild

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

private theorem det_eight {R : Type*} [CommRing R] (M : Matrix (Fin 7) (Fin 7) R) (π : R)
    (entry : ∀ i j,π^(credit j-debit i)∣M i j) : π^8∣M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have sumD : (∑ i : Fin 7,debit (σ i))=22 := by
    rw [Equiv.sum_comp]
    decide +kernel
  have sumC : (∑ i : Fin 7,credit i)=30 := by decide +kernel
  have per (i : Fin 7) : credit i≤debit (σ i)+(credit i-debit (σ i)) := by omega
  have tot := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => per i)
  rw [Finset.sum_add_distrib,sumC,sumD] at tot
  apply (pow_dvd_pow _ (show 8≤∑ i : Fin 7,(credit i-debit (σ i)) by omega)).trans
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => entry (σ i) i)

noncomputable def quartic {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  monomial 4 a+monomial 2 b+C c

noncomputable def cubic {R : Type*} [CommRing R] (d e f g : R) : R[X] :=
  monomial 3 d+monomial 2 e+monomial 1 f+C g

private def sylvesterForm {R : Type*} [CommRing R] (a b c d e f g : R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of ![![g,0,0,0,c,0,0],
    ![f,g,0,0,0,c,0],
    ![e,f,g,0,b,0,c],
    ![d,e,f,g,0,b,0],
    ![0,d,e,f,a,0,b],
    ![0,0,d,e,0,a,0],
    ![0,0,0,d,0,0,a]]

private theorem sylvester_form {R : Type*} [CommRing R] (a b c d e f g : R) :
    Polynomial.sylvester (quartic a b c) (cubic d e f g) 4 3=sylvesterForm a b c d e f g := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Polynomial.sylvester,Fin.addCases,sylvesterForm,quartic,cubic,Finsupp.single_apply,
      Matrix.of_apply,Polynomial.coeff_monomial,Polynomial.coeff_C,Set.mem_Icc]

/-- Local high-order cubic–quartic bound. The proof works without normalization
or separability because each Sylvester term has at least eight orders. -/
theorem resultant_eight {R : Type*} [CommRing R] (π a b c d e f g : R)
    (β : π∣b) (γ : π^4∣c) (ε : π^2∣f) (κ : π^4∣g) :
    π^8∣(quartic a b c).resultant (cubic d e f g) 4 3 := by
  rw [Polynomial.resultant,sylvester_form]
  apply det_eight
  have weak {k l : ℕ} {z : R} (large : π^l∣z) (le : k≤l) : π^k∣z :=
    (pow_dvd_pow _ le).trans large
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [debit,credit,sylvesterForm,Matrix.of_apply] <;>
    first
    | exact γ
    | exact ε
    | exact κ
    | simpa only [pow_one] using β
    | exact weak (k:=2) γ (by decide)
    | exact weak (k:=3) κ (by decide)
    | simpa only [pow_one] using weak (k:=1) κ (by decide)
    | simpa only [pow_one] using weak (k:=1) ε (by decide)

theorem factor_resultant {R : Type*} [CommRing R] [Nontrivial R] (h v : R[X])
    (hd : h.natDegree≤4) (vd : v.natDegree≤3) :
    h.resultant (X*v) 4 5=(h.coeff 4)*(h.coeff 0)*(h.resultant v 4 3) := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le vd
  have dx : (X*v).natDegree≤1+v.natDegree := natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)
  have hg := resultant_mul_right h (Polynomial.X : R[X]) v 4 hd
  simp only [natDegree_X] at hg
  have hx : h.resultant Polynomial.X 4 1=h.coeff 0 := by
    calc
      _ = h.resultant ((Polynomial.X : R[X])^(1:ℕ)) 4 1 := by rw [pow_one]
      _ = (-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ) := resultant_X_pow_right h 4 1 hd
      _ = _ := by ring
  rw [hx] at hg
  calc
    _ = (h.coeff 4)^(l+1)*h.resultant (X*v) 4 (1+v.natDegree) := by
      have num : (5:ℕ)=(1+v.natDegree)+(l+1) := by omega
      conv_lhs => arg 4; rw [num]
      exact resultant_add_right_deg _ _ _ _ _ dx
    _ = _ := by
      have pad : h.resultant v 4 3=(h.coeff 4)^l*h.resultant v 4 v.natDegree := by
        conv_lhs => arg 4; rw [e]
        exact resultant_add_right_deg _ _ _ _ l le_rfl
      rw [pad,hg,pow_succ]
      ring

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


theorem regular_miss_order {K : Type*} [Field K]
    (x : K) (a c R : K[X]) (ha : a.eval x≠0) (hc : c.eval x≠0)
    (nz : R≠0) (p : (X-C x)^11∣a*c*R) : (X-C x)^11∣R := by
  have acn : a*c≠0 := mul_ne_zero (fun h => ha (by simp [h])) (fun h => hc (by simp [h]))
  have n : a*c*R≠0 := mul_ne_zero acn nz
  have t := (le_rootMultiplicity_iff n).mpr p
  rw [rootMultiplicity_mul n,rootMultiplicity_mul acn,rootMultiplicity_eq_zero ha,rootMultiplicity_eq_zero hc,
    zero_add,zero_add] at t
  exact (le_rootMultiplicity_iff nz).mp t

theorem regular_fit_low_order {K : Type*} [Field K]
    (x : K) (a c R : K[X]) (ha : a.eval x≠0) (hc : ¬(X-C x)^4∣c)
    (nz : R≠0) (p : (X-C x)^11∣a*c*R) : (X-C x)^8∣R := by
  have acn : a*c≠0 := mul_ne_zero (fun h => ha (by simp [h])) (fun h => hc (by simp [h]))
  have n : a*c*R≠0 := mul_ne_zero acn nz
  have t := (le_rootMultiplicity_iff n).mpr p
  rw [rootMultiplicity_mul n,rootMultiplicity_mul acn,rootMultiplicity_eq_zero ha,zero_add] at t
  have cbs : c.rootMultiplicity x<4 := Nat.lt_of_not_ge
    (fun e => hc ((le_rootMultiplicity_iff (right_ne_zero_of_mul acn)).mp e))
  exact (le_rootMultiplicity_iff nz).mp (by omega)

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

theorem uniform_scalar_contradiction (W u : ℕ) (w : W≤5506192) (u_cap : u≤1482749)
    (inequality : 11*2097152-3*u≤7*W-19*1048575+3) : False := by omega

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

private theorem char_add (p : K[X]) : p+p=0 := CharTwo.add_self_eq_zero p

private theorem derivative_twice (p : K[X]) : p.derivative.derivative=0 := by
  apply Polynomial.ext
  intro n
  rw [coeff_derivative,coeff_derivative,coeff_zero]
  rw [Nat.cast_add,Nat.cast_one]
  by_cases o : n%2=0
  · have eq : n=2*(n/2) := by omega
    have hn : (n:K)=0 := by
      have h := congrArg (fun a : ℕ => (a:K)) eq
      push_cast at h
      simpa only [CharTwo.two_eq_zero,zero_mul] using h
    have hz : (n:K)+1+1=0 := by
      rw [hn,zero_add]
      exact CharTwo.add_self_eq_zero (1:K)
    rw [hz,mul_zero,zero_mul]
  · have eq : n+1=2*(n/2+1) := by omega
    have hz : (n:K)+1=0 := by
      have h := congrArg (fun a : ℕ => (a:K)) eq
      push_cast at h
      simpa only [CharTwo.two_eq_zero,zero_mul] using h
    rw [hz,mul_zero]

private theorem quartic_shape (D : KerD45Data) : D.f1=quartic (D.gj 2) (D.gj 1) (D.gj 0) := by
  rw [D.f1_eq_sum,Fin.sum_univ_three,quartic]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.mul_zero,Nat.mul_one,
    pow_zero,mul_one,map_zero,←C_mul_X_pow_eq_monomial]
  ring

private theorem translate_even_quartic {F : Type*} [CommRing F] [CharP F 2] (a b c p : F) :
    taylor p (quartic a b c)=quartic a b ((quartic a b c).eval p) := by
  have sq : ((X : F[X])+C p)^2=X^2+C (p^2) := by
    rw [add_pow_char (p:=2),map_pow (Polynomial.C : F→+*F[X]) p 2]
  have four : ((X : F[X])+C p)^4=X^4+C (p^4) := by
    have h := add_pow_char_pow (p:=2) (n:=2) (X : F[X]) (C p)
    simpa only [show (2:ℕ)^2=4 by decide,←map_pow (Polynomial.C : F→+*F[X])] using h
  simp only [quartic,map_add,taylor_monomial,taylor_C,eval_add,eval_monomial,eval_C,sq,four]
  simp only [←C_mul_X_pow_eq_monomial,map_add,map_mul]
  ring

private theorem translated_quartic (D : KerD45Data) :
    taylor D.P D.f1=quartic (D.gj 2) (D.gj 1) (D.f1.eval D.P) := by
  rw [quartic_shape D]
  exact translate_even_quartic _ _ _ _

private theorem taylor_coeff_sum {R : Type*} [CommRing R] (p : R[X]) (x : R) (n k : ℕ)
    (d : p.natDegree<n) :
    (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)) := by
  nth_rw 1 [p.as_sum_range' n d]
  simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]

private theorem f0_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) : D.f0.natDegree≤4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_ne j 5 with eq|ne
  · subst j
    have l := D.f0_coeff_odd 2
    change D.f0.coeff 5=(D.Bj 2).comp (X^2) at l
    rw [l,←derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)]
    exact even
  · exact coeff_eq_zero_of_natDegree_lt (D.f0_natDegree_le.trans_lt (by omega))

noncomputable def H (D : KerD45Data) : BiPoly K := taylor D.P D.f1
noncomputable def G (D : KerD45Data) : BiPoly K := taylor D.P (D.f0+C D.P.derivative*D.f1)
noncomputable def V (D : KerD45Data) : BiPoly K := (G D).divX
noncomputable def R (D : KerD45Data) : K[X] := (H D).resultant (V D) 4 3

private theorem g_base_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    (D.f0+C D.P.derivative*D.f1).natDegree≤4 :=
  (natDegree_add_le _ _).trans (max_le (f0_degree D even)
    (natDegree_mul_le.trans (by rw [natDegree_C,zero_add,D.f1_natDegree_eq])))

private theorem v_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) : (V D).natDegree≤3 := by
  rw [V,natDegree_divX_eq_natDegree_tsub_one,G,natDegree_taylor]
  exact Nat.sub_le_sub_right (g_base_degree D even) 1

private theorem translated_constant_zero {F : Type*} [Field F] [CharP F 2] (Q : ContactPoly F)
    (linear : Q.natDegree≤1) (P : F[X]) (on : evalContact Q P=0) :
    (taylor P (Q.coeff 0+C P.derivative*Q.coeff 1)).coeff 0=0 := by
  rw [B6407ScalarSecant.eval_linear Q linear P] at on
  rw [taylor_coeff_zero,eval_add,eval_mul,eval_C,mul_comm P.derivative]
  exact on

private theorem g_factor (D : KerD45Data) (linear : D.F.natDegree≤1) : G D=X*V D := by
  have hroot : evalContact D.F D.P=0 := by
    unfold KerD45Data.F
    exact D.hFvan
  have e : (G D).coeff 0=0 := by
    simpa only [G,KerD45Data.f0,KerD45Data.f1] using translated_constant_zero D.F linear D.P hroot
  simpa only [V,e,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add (G D)).symm

private theorem f1_C_degree (D : KerD45Data) : (H D).natDegree=4 :=
  (natDegree_taylor _ _).trans D.f1_natDegree_eq

private theorem factor_identity (D : KerD45Data) (linear : D.F.natDegree≤1) (even : (D.gj 2).derivative=0) :
    D.ResY=(D.gj 2)*(D.f1.eval D.P)*R D := by
  have trans : (H D).resultant (G D) 4 5 =
      D.f1.resultant (D.f0+C D.P.derivative*D.f1) 4 5 :=
    padded_taylor _ _ _ D.f1_natDegree_eq ((g_base_degree D even).trans (by decide))
  have add : D.f1.resultant (D.f0+C D.P.derivative*D.f1) 4 5 = D.f1.resultant D.f0 4 5 := by
    rw [mul_comm (C D.P.derivative)]
    exact resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_C]; decide) D.f1_natDegree_eq.le
  have sym : D.f1.resultant D.f0 4 5=D.ResY := by
    unfold KerD45Data.ResY
    rw [resultant_comm D.f1 D.f0]
    rw [show (-1:K[X])^(4*5:ℕ)=1 by ring,one_mul]
  have a : (H D).coeff 4=D.gj 2 := by
    rw [H,translated_quartic D]
    simp [quartic,Polynomial.coeff_monomial,Finsupp.single_apply]
  have c : (H D).coeff 0=D.f1.eval D.P := taylor_coeff_zero _ _
  rw [←sym,←add,←trans,g_factor D linear,factor_resultant _ _ (f1_C_degree D).le (v_degree D even),a,c,R]

private theorem translated_linear_derivative {F : Type*} [Field F] [CharP F 2]
    (Q : ContactPoly F) (linear : Q.natDegree≤1) (inv : contactDeriv Q=0) (P : F[X]) :
    (taylor P (Q.coeff 0+C P.derivative*Q.coeff 1)).coeff 1=((Q.coeff 1).eval P).derivative := by
  obtain ⟨h,g⟩ := B6407ScalarSecant.contact_coefficients Q linear inv
  rw [taylor_coeff_one,derivative_add,derivative_C_mul,h,mul_zero,add_zero,g]
  exact (derivative_eval_of_derivative_eq_zero (Q.coeff 1) P h).symm

private theorem v_constant (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0) :
    (V D).coeff 0=(D.f1.eval D.P).derivative := by
  rw [V,coeff_divX,G]
  simpa only [KerD45Data.f0,KerD45Data.f1] using translated_linear_derivative D.F linear inv D.P

private theorem taylor_degree4_second {F : Type*} [CommRing F] [CharP F 2] (p : F[X]) (x : F)
    (deg : p.natDegree≤4) : (taylor x p).coeff 2=p.coeff 2+p.coeff 3*x := by
  have three : (3:F)=1 := by linear_combination (CharP.cast_eq_zero F 2)
  have six : (6:F)=0 := by linear_combination 3*(CharP.cast_eq_zero F 2)
  rw [taylor_coeff_sum p x 5 2 (deg.trans_lt (by decide))]
  norm_num [Finset.sum_range_succ]
  simp only [show Nat.choose 3 2=3 by decide +kernel,show Nat.choose 4 2=6 by decide +kernel,
    Nat.cast_ofNat,three,six,mul_one,mul_zero,add_zero]

private theorem v_linear_square (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    ((V D).coeff 1).derivative=0 := by
  have e : (V D).coeff 1 = D.f0.coeff 2 + D.f0.coeff 3*D.P+D.P.derivative*(D.gj 1) := by
    rw [V,coeff_divX,G,taylor_degree4_second _ _ (g_base_degree D even)]
    have b : D.f1.coeff 2=D.gj 1 := D.f1_coeff_even 1
    simp only [coeff_add,coeff_C_mul,b,D.f1_coeff_odd 3 (by decide),mul_zero,add_zero]
    abel
  have dd : (D.f0.coeff 2).derivative=0 := by
    rw [show D.f0.coeff 2=(D.Pj 1).comp (X^2) from D.f0_coeff_even 1,derivative_comp_X_sq_char2]
  have d3 : (D.f0.coeff 3).derivative=0 := by
    rw [show D.f0.coeff 3=(D.Bj 1).comp (X^2) from D.f0_coeff_odd 1,derivative_comp_X_sq_char2]
  have g : (D.gj 1).derivative=D.f0.coeff 3 := by
    rw [KerD45Data.gj,derivative_even_odd_char2]
    exact (D.f0_coeff_odd 1).symm
  rw [e,derivative_add,derivative_add,derivative_mul,derivative_mul,dd,d3,derivative_twice,g]
  simpa only [zero_add,zero_mul,mul_comm D.P.derivative] using char_add (D.f0.coeff 3*D.P.derivative)

private theorem coeff_weight {w W : ℕ} {p : BiPoly K} (hw : wdegBi w p≤W)
    (j : ℕ) (ne : p.coeff j≠0) : (p.coeff j).natDegree+j*w≤W := by
  exact (wdegBi_le_iff w W p).mp hw j _ (leadingCoeff_ne_zero.mpr ne)

private theorem taylor_weight {w W : ℕ} {p : BiPoly K} (hw : wdegBi w p≤W)
    (P : K[X]) (cap : P.natDegree≤w) :
    wdegBi w (taylor P p)≤W := by
  rw [wdegBi_le_iff]
  intro j i ne
  rw [taylor_coeff_sum p P _ j (Nat.lt_succ_self p.natDegree),Polynomial.finsetSum_coeff] at ne
  obtain ⟨k,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  let v := p.coeff k*(P^(k-j)*(k.choose j:K[X]))
  have nzv : v.coeff i≠0 := nz
  have n1 : p.coeff k≠0 := by intro z; exact nz (by rw [z,zero_mul,coeff_zero])
  have low : j≤k := by
    by_contra h
    exact nz (by rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,mul_zero,mul_zero,coeff_zero])
  have vv : v.natDegree≤(p.coeff k).natDegree+(k-j)*w := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_left
    apply natDegree_mul_le.trans
    have n0 : (k.choose j:K[X]).natDegree=0 := by rw [←C_eq_natCast,natDegree_C]
    rw [n0,add_zero]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ cap)
  have a := (le_natDegree_of_ne_zero nzv).trans vv
  have b := coeff_weight hw k n1
  have c : (k-j)*w+j*w=k*w := by rw [←Nat.add_mul,Nat.sub_add_cancel low]
  omega

private theorem input_weight (D : KerD45Data) (wgt : wdeg wY D.F≤D.W_F) :
    wdegBi wY (D.f0+C D.P.derivative*D.f1)≤D.W_F := by
  have f0 : wdegBi wY D.f0≤D.W_F := by simpa only [KerD45Data.f0,zero_mul,Nat.sub_zero] using wdegBi_coeff_le wgt 0
  have f1 : wdegBi wY D.f1≤D.W_F-(wY-1) := by
    simpa only [KerD45Data.f1,one_mul] using wdegBi_coeff_le wgt 1
  have cdeg : D.P.derivative.natDegree≤wY-1 := (natDegree_derivative_le _).trans (Nat.sub_le_sub_right D.hPdeg _)
  rw [wdegBi_le_iff]
  intro j i he
  by_cases h : (D.f0.coeff j).coeff i=0
  · rw [coeff_add,coeff_C_mul] at he
    rw [coeff_add,h,zero_add] at he
    have n : D.f1.coeff j≠0 := by intro z; exact he (by simp [z])
    have degree := (le_natDegree_of_ne_zero he).trans
      (natDegree_mul_le.trans (Nat.add_le_add_right cdeg (D.f1.coeff j).natDegree))
    have w := coeff_weight f1 j n
    have base : wY-1≤D.W_F := by have a := D.hWF_lo; have w : wY=1048575 := rfl; omega
    omega
  · exact (wdegBi_le_iff _ _ _).mp f0 j i h

theorem degree_bound (D : KerD45Data) (wgt : wdeg wY D.F≤D.W_F)
    (even : (D.gj 2).derivative=0) : (R D).natDegree≤7*D.W_F-19*1048575+3 := by
  have hw : wdegBi wY (H D)≤D.W_F-(wY-1) := by
    apply taylor_weight _ D.P D.hPdeg
    simpa only [KerD45Data.f1,one_mul] using wdegBi_coeff_le wgt 1
  have gw : wdegBi wY (G D)≤D.W_F := taylor_weight (input_weight D wgt) D.P D.hPdeg
  have vw : wdegBi wY (V D)≤D.W_F-wY := by
    rw [wdegBi_le_iff]
    intro j i ne
    rw [V,coeff_divX] at ne
    have v := (wdegBi_le_iff wY D.W_F _).mp gw (j+1) i ne
    rw [Nat.add_mul,one_mul] at v
    omega
  have upper := natDegree_resultant_le_wdegBi wY (D.W_F-(wY-1)) (D.W_F-wY)
    4 3 (H D) (V D) hw vw (f1_C_degree D).le (v_degree D even)
  have large := D.hWF_lo
  have wy : wY=1048575 := rfl
  have u : (R D).natDegree≤_ := upper
  omega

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

private theorem native_fibre_zero (D : KerD45Data) (i : I) (two : D.k i=2) (j : ℕ) (sm : j<3) :
    (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff j=0 ∧
      (taylor (D.y i) (D.f1.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff j=0 := by
  obtain ⟨a,b⟩ := D.local_biMult_f0_f1 i
  have lt : 0+j<2*D.k i-1 := by rw [two]; omega
  exact ⟨(fibre_coeff _ _ _ _).symm ▸ a 0 j lt,(fibre_coeff _ _ _ _).symm ▸ b 0 j lt⟩

private theorem linear_root (D : KerD45Data) (i : I) (two : D.k i=2)
    (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i) :
    ((V D).coeff 1).eval (BinaryIRSProfile.domain i)=0 := by
  let x := BinaryIRSProfile.domain i
  have ⟨g,h⟩ := native_fibre_zero D i two 2 (by decide)
  change D.P.eval x=D.y i at fit
  have ex : ((G D).map (evalRingHom x)).coeff 2=0 := by
    rw [G,Polynomial.map_taylor,Polynomial.coe_evalRingHom,fit]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.coe_evalRingHom,
      map_add,taylor_mul,taylor_C,coeff_add,coeff_C_mul]
    rw [g,h,mul_zero,add_zero]
  rw [V,coeff_divX]
  simpa only [coeff_map,Polynomial.coe_evalRingHom] using ex

private theorem fibre_middle (D : KerD45Data) (i : I) (two : D.k i=2) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  let x := BinaryIRSProfile.domain i
  let F := D.f1.map (evalRingHom x)
  have deg : F.natDegree<5 := natDegree_map_le.trans_lt (D.f1_natDegree_eq.trans_lt (by decide))
  have h := (native_fibre_zero D i two 2 (by decide)).2
  change (taylor (D.y i) F).coeff 2=0 at h
  rw [taylor_coeff_sum F (D.y i) 5 2 deg] at h
  have six : (6:K)=0 := by linear_combination 3*(CharP.cast_eq_zero K 2)
  norm_num [Finset.sum_range_succ,F,coeff_map,Polynomial.coe_evalRingHom] at h
  rw [D.f1_coeff_odd 3 (by decide),eval_zero,zero_mul,add_zero,show Nat.choose 4 2=6 by decide +kernel,Nat.cast_ofNat,six,mul_zero,mul_zero,add_zero] at h
  exact (D.f1_coeff_even 1) ▸ h

private theorem f1_at_fibre (D : KerD45Data) (x t : K) :
    ((D.f1.map (evalRingHom x)).eval t) =
      (D.gj 2).eval x*t^4+(D.gj 1).eval x*t^2+(D.gj 0).eval x := by
  rw [quartic_shape D]
  simp only [quartic,Polynomial.map_add,Polynomial.map_monomial,Polynomial.map_C,
    Polynomial.coe_evalRingHom,eval_add,eval_monomial,eval_C]

private theorem regular_denominator (D : KerD45Data) (i : I) (two : D.k i=2)
    (regular : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (miss : D.P.eval (BinaryIRSProfile.domain i)≠D.y i) :
    (D.f1.eval D.P).eval (BinaryIRSProfile.domain i)≠0 := by
  intro zero
  let x := BinaryIRSProfile.domain i
  let F := D.f1.map (evalRingHom x)
  have mid := fibre_middle D i two
  have y0 := (native_fibre_zero D i two 0 (by decide)).2
  rw [taylor_coeff_zero,f1_at_fibre,mid,zero_mul,add_zero] at y0
  have atP : F.eval (D.P.eval x)=0 :=
    (Polynomial.eval_map_apply (p:=D.f1) (evalRingHom x) D.P).trans zero
  change (D.f1.map (evalRingHom x)).eval (D.P.eval x)=0 at atP
  rw [f1_at_fibre,mid,zero_mul,add_zero] at atP
  have e : (D.gj 2).eval x*((D.P.eval x)^4-(D.y i)^4)=0 := by linear_combination atP-y0
  have ep : (D.P.eval x-D.y i)^4=0 := by
    rw [show (4:ℕ)=2^2 by decide,sub_pow_char_pow]
    exact (mul_eq_zero.mp e).resolve_left regular
  exact miss (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ep))

private theorem derivative_four {p : K[X]} (x : K) (d : (X-C x)^4∣p) : (X-C x)^4∣p.derivative := by
  obtain ⟨v,hv⟩ := d
  rw [hv,derivative_mul,derivative_pow]
  have c4 : (4:K)=0 := by linear_combination 2*(CharP.cast_eq_zero K 2)
  rw [show ((4:ℕ):K)=0 from c4,Polynomial.C_0,zero_mul,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _

private theorem linear_square_order (D : KerD45Data) (even : (D.gj 2).derivative=0)
    (i : I) (two : D.k i=2) (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i) :
    (X-C (BinaryIRSProfile.domain i))^2∣(V D).coeff 1 := by
  obtain ⟨p,eq⟩ := (derivative_eq_zero_iff_sq _).mp (v_linear_square D even)
  have h := linear_root D i two fit
  rw [eq,eval_pow] at h
  rw [eq]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero h)) 2

private theorem cubic_shape {F : Type*} [CommRing F] (p : F[X]) (cap : p.natDegree≤3) :
    p=cubic (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  nth_rw 1 [p.as_sum_range' 4 (cap.trans_lt (by decide))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,cubic,monomial_zero_left]
  abel

private theorem v_shape (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    V D=cubic ((V D).coeff 3) ((V D).coeff 2) ((V D).coeff 1) ((V D).coeff 0) :=
  cubic_shape _ (v_degree D even)

private theorem fit_high_order (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (even : (D.gj 2).derivative=0) (i : I) (two : D.k i=2)
    (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i)
    (hc : (X-C (BinaryIRSProfile.domain i))^4∣D.f1.eval D.P) :
    (X-C (BinaryIRSProfile.domain i))^8∣R D := by
  let x := BinaryIRSProfile.domain i
  have hb : (X-C x)∣D.gj 1 := dvd_iff_isRoot.mpr (fibre_middle D i two)
  have hv : (X-C x)^4∣(V D).coeff 0 := by
    rw [v_constant D linear inv]
    exact derivative_four x hc
  change (X-C x)^8∣(H D).resultant (V D) 4 3
  rw [H,translated_quartic D,v_shape D even]
  exact resultant_eight _ _ _ _ _ _ _ _ hb hc (linear_square_order D even i two fit) hv

/-- The native regular-site inequality when the quartic leading coefficient
has zero spatial derivative. The chosen regular sites may be an arbitrary subset. -/
theorem regular_bound (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (wgt : wdeg wY D.F≤D.W_F) (even : (D.gj 2).derivative=0) (S : Finset I)
    (two : ∀ i∈S,D.k i=2) (regular : ∀ i∈S,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    let fits := Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i
    11*S.card-3*(S∩fits).card≤7*D.W_F-19*1048575+3 := by
  classical
  let fits := Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i
  have eq := factor_identity D linear even
  have nz : R D≠0 := by
    intro z
    apply D.ResY_ne_zero
    rw [eq,z,mul_zero]
  have old (i : I) (hi : i∈S) :
      (X-C (BinaryIRSProfile.domain i))^11∣(D.gj 2)*(D.f1.eval D.P)*R D := by
    rw [←eq]
    simpa only [two i hi,KerD45Data.resOrdU0,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
      ↓reduceIte] using D.pow_dvd_ResY_U0 i
  apply count_orders BinaryIRSProfile.domain (R D) nz S fits D.W_F (degree_bound D wgt even)
  · intro i hi yes
    by_cases hp : (X-C (BinaryIRSProfile.domain i))^4∣D.f1.eval D.P
    · exact fit_high_order D linear inv even i (two i hi) (Finset.mem_filter.mp yes).2 hp
    · exact regular_fit_low_order _ _ _ _ (regular i hi) hp nz (old i hi)
  · intro i hi no
    have nf : D.P.eval (BinaryIRSProfile.domain i)≠D.y i := fun h =>
      no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact regular_miss_order _ _ _ _ (regular i hi) (regular_denominator D i (two i hi) (regular i hi) nf) nz (old i hi)

theorem uniform_excluded (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (wgt : wdeg wY D.F≤D.W_F) (even : (D.gj 2).derivative=0)
    (two : ∀ i,D.k i=2) (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (wf : D.W_F≤5506192)
    (cap : (Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i).card≤1482749) :
    False := by
  have h := regular_bound D linear inv wgt even Finset.univ (fun i _ => two i) (fun i _ => regular i)
  simp only [Finset.card_univ,BinaryLargeGap.index_card,Finset.univ_inter] at h
  exact uniform_scalar_contradiction _ _ wf cap h

end ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative

end Merged_RegularMissNative6407
end UnitOfRegularMissNative6407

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

theorem content_ne (D : KerD45Data) : spatialContent D≠0 := by
  intro z
  exact D.g2_ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp z).1

theorem content_dvd_g2 (D : KerD45Data) : spatialContent D∣D.gj 2 :=
  EuclideanDomain.gcd_dvd_left _ _

theorem content_degree_general (D : KerD45Data) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    (spatialContent D).natDegree≤D.W_F-5486240 := by
  let C₀ := spatialContent D
  have d2 : C₀∣D.gj 2 := content_dvd_g2 D
  have d10 : C₀∣EuclideanDomain.gcd (D.gj 1) (D.gj 0) := EuclideanDomain.gcd_dvd_right _ _
  have dj : ∀ j : Fin 3,C₀∣D.gj j := by
    intro j
    fin_cases j
    · exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
    · exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
    · exact d2
  have dv : C₀∣D.f1.eval D.P := by
    rw [D.f1_eq_sum,←coe_evalRingHom,map_sum]
    apply Finset.dvd_sum
    intro j _
    simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (dj j) _
  let ell (i : I) := (X-C (BinaryIRSProfile.domain i))^3
  have locD : ∀ i,C₀.eval (BinaryIRSProfile.domain i)≠0 := by
    intro i h
    obtain ⟨p,e⟩ := d2
    exact regular i (by rw [e,eval_mul,h,zero_mul])
  have locCop (i : I) : IsCoprime C₀ (ell i) := by
    have c : IsCoprime (X-C (BinaryIRSProfile.domain i)) C₀ :=
      (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => locD i (dvd_iff_isRoot.mp h))
    exact c.symm.pow_right
  have prodCop (s : Finset I) : IsCoprime C₀ (∏ i∈s,ell i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact isCoprime_one_right
    | @insert i s h ih =>
      rw [Finset.prod_insert h]
      exact (locCop i).mul_right ih
  have prodD : (∏ i∈D.Az,ell i)∣D.f1.eval D.P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ diff
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => diff (BinaryIRSProfile.domain.injective e))))).pow
    · intro i hi
      simpa only [ell,uniform i] using D.pow_dvd_f1_eval_P i hi
  have combined := (prodCop D.Az).mul_dvd dv prodD
  have deg := natDegree_le_of_dvd combined D.f1_eval_P_ne_zero
  have ne : (∏ i∈D.Az,ell i)≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [natDegree_mul (content_ne D) ne,natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at deg
  simp only [ell,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at deg
  have w := D.natDegree_f1_eval_P_le
  norm_num [wY] at w
  have h : 1479222≤D.Az.card := le_trans (by decide : 1479222 ≤ B6407HybridP64.A) D.hAz_card
  omega

theorem content_degree (D : KerD45Data) (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    (spatialContent D).natDegree≤23760 := by
  simpa [wf] using content_degree_general D uniform regular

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

noncomputable def exteriorOrdinate {D : KerD45Data} (S : KerD45Syzygy D) (x : L) : L :=
  (S.R.map ι).eval x/(((S.p.comp (X^2)).map ι).eval x)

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

theorem syzygy_no_joint_roots {D : KerD45Data} (S : KerD45Syzygy D) :
    ∀ z : L,¬((S.p.map ι).eval z=0 ∧ (S.b.map ι).eval z=0 ∧ (S.c.map ι).eval z=0) := by
  intro x hz
  have dv (p : K[X]) (e : (p.map ι).eval x=0) : minpoly K x∣p := by
    apply minpoly.dvd K x
    simpa only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map] using e
  exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).not_isUnit
    (S.hcop _ (dv S.p hz.1) (dv S.c hz.2.2) (dv S.b hz.2.1))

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

noncomputable abbrev pointFibre (Q : BiPoly L) (x : L) : L[X] :=
  Q.map (evalRingHom x)

theorem slope_at_point (D : KerD45Data) (x : L) :
    pointFibre ((mapCPoly ι D.F).coeff 1) x=
      C (((D.gj 2).map ι).eval x)*X^4+C (((D.gj 1).map ι).eval x)*X^2+
        C (((D.gj 0).map ι).eval x) := by
  simp only [pointFibre,mapCPoly,coe_mapRingHom,coeff_map]
  have e : D.f1=D.F.coeff 1 := by unfold KerD45Data.f1; rfl
  rw [←e,D.f1_eq_sum]
  rw [Fin.sum_univ_three]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
  ring

theorem f0_at_point (D : KerD45Data) (x y : L) :
    (pointFibre ((mapCPoly ι D.F).coeff 0) x).eval y=
      ∑ j : Fin 3,((((D.Pj j).comp (X^2)).map ι).eval x+
        (((D.gj j).map ι).derivative.eval x)*y)*y^(2*j.val) := by
  simp only [pointFibre,mapCPoly,coe_mapRingHom,coeff_map]
  have e : D.f0=D.F.coeff 0 := by unfold KerD45Data.f0; rfl
  rw [←e,D.f0_eq_sum,Polynomial.map_sum,Polynomial.map_sum,←coe_evalRingHom,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    coe_mapRingHom,coe_evalRingHom,eval_C,eval_X,eval_mul,eval_add,eval_pow,
    derivative_map,gj_derivative,pow_succ]
  ring

theorem common_exterior_points_band {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-((D.W_F-5242874)-(denominator (D.gj 2)).natDegree)/2-(spatialContent D).natDegree≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0 ∧ ((spatialContent D).map ι).eval x≠0) := by
  let a := (D.gj 2).map ι
  let b := (D.gj 1).map ι
  let c := (D.gj 0).map ι
  let δ := (S.p.comp (X^2)).map ι
  let B := S.R.map ι
  let M := Ndom.map ι
  let C₀ := (spatialContent D).map ι
  let d := (denominator (D.gj 2)).map ι
  have ain := D.g2_ne_zero
  have na : a≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ain
  have nc : C₀≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (content_ne D)
  obtain ⟨g,ng,gFlat,factor⟩ := denominator_factor (D.gj 2) ain
  have nf : g.map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ng
  have nd : d≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr
    (denominator_nonzero_and_relation _ ain).1
  have cp : IsCoprime d d.derivative := by
    rw [show d.derivative=(derivative (denominator (D.gj 2))).map ι by rw [derivative_map]]
    exact (reduced_coprime _ ain).map (mapRingHom ι)
  have ff : g.map ι*d=a := by
    change g.map ι*(denominator (D.gj 2)).map ι=(D.gj 2).map ι
    rw [←Polynomial.map_mul,factor]
  have gZ : (g.map ι).derivative=0 := by rw [derivative_map,gFlat,Polynomial.map_zero]
  have ad : a.natDegree≤(D.W_F-5242874) := natDegree_map_le.trans (by simpa [wY] using D.natDegree_gj_le 2)
  have cd : C₀.natDegree≤(spatialContent D).natDegree := natDegree_map_le
  obtain ⟨E,size,selected⟩ := simple_roots_of_factorization a C₀ (g.map ι) d na nc nf nd gZ ff cp
    (D.W_F-5242874) (spatialContent D).natDegree ad cd (IsAlgClosed.splits _)
  have dt : d.natDegree=(denominator (D.gj 2)).natDegree := natDegree_map_eq_of_injective ι.injective _
  rw [dt] at size
  obtain ⟨κ,_,Oz⟩ := native_op_zero S wf uniform
  have Oz' : op a (κ.map ι) (M*(b*B^2+c*δ^2))=0 := by
    have e := congrArg (Polynomial.map ι) Oz
    simpa only [map_op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero] using e
  have syz (j : Fin 3) : (((D.gj j).map ι)*B).derivative=δ*((D.Pj j).comp (X^2)).map ι := by
    have e := congrArg (Polynomial.map ι) (syzygy_derivative S j)
    simpa only [←derivative_map,Polynomial.map_mul] using e
  refine ⟨E,size,?_⟩
  intro x xE
  obtain ⟨xa,xad,xc⟩ := selected x xE
  have apart (i : I) : ι (BinaryIRSProfile.domain i)≠x := by
    intro eq
    rw [←eq] at xa
    exact regular i (ι.injective (by simpa only [a,eval_map_apply,map_zero] using xa))
  have xm : M.eval x≠0 := map_locator_at x apart
  have off : ¬(b.eval x=0∧c.eval x=0) := by
    intro h
    have e := gcd_of_joint_roots (D.gj 1) (D.gj 0) x h.1 h.2
    exact xc (gcd_of_joint_roots (D.gj 2) _ x xa e)
  have pp : δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0 := by
    have eqδ : δ=(S.p.map ι).comp (X^2) := by simp [δ,Polynomial.map_comp]
    have eqB : B=(S.b.map ι).comp (X^2)+X*(S.c.map ι).comp (X^2) := by
      simp [B,KerD45Syzygy.R,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul]
    rw [eqδ,eqB]
    exact no_joint_syzygy_zero _ _ _ (syzygy_no_joint_roots S) x
  have δn := denominator_nonzero_at_simple_root a b c δ B _ _ _ x xa xad off pp (syz 2) (syz 1) (syz 0)
  obtain ⟨bn,root⟩ := exterior_quadratic a b c δ B M (κ.map ι) x Oz' xa xad xm δn off
  let y := exteriorOrdinate S x
  have ym : y=B.eval x/δ.eval x := rfl
  have r : b.eval x*y^2+c.eval x=0 := root
  have slopes : (∑ j : Fin 3,((D.gj j).map ι).eval x*y^(2*j.val))=0 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,one_mul]
    change c.eval x+b.eval x*y^2+a.eval x*y^4=0
    rw [xa,zero_mul,add_zero,add_comm]
    exact r
  have f0 : (pointFibre ((mapCPoly ι D.F).coeff 0) x).eval y=0 := by
    rw [f0_at_point]
    exact exterior_slope_free (fun j => (D.gj j).map ι) (fun j => ((D.Pj j).comp (X^2)).map ι)
      (fun j : Fin 3 => 2*j.val) δ B x δn syz slopes
  refine ⟨apart,f0,?_,bn,δn,xc⟩
  rw [slope_at_point]
  change taylor y (C (a.eval x)*X^4+C (b.eval x)*X^2+C (c.eval x))=_
  rw [xa,C_0,zero_mul,zero_add]
  simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
  rw [add_pow_char _ _ 2,mul_add,←map_pow,←C_mul,add_assoc,←map_add,r,map_zero,add_zero,
    C_mul_X_pow_eq_monomial]

theorem common_exterior_points_with_content {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-(spatialContent D).natDegree≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0 ∧ ((spatialContent D).map ι).eval x≠0) := by
  have b := common_exterior_points_band S (show D.W_F≤5511799 by omega) uniform regular
  simpa [wf] using b

theorem common_exterior_points_with_unit {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-23760≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
        ((S.p.comp (X^2)).map ι).eval x≠0) := by
  obtain ⟨E,size,selected⟩ := common_exterior_points_with_content S wf uniform regular
  have cd := content_degree D wf uniform regular
  refine ⟨E,(Nat.sub_le_sub_left cd _).trans size,?_⟩
  intro x hx
  obtain ⟨apart,froot,quad,nz,dnz,_⟩ := selected x hx
  exact ⟨apart,froot,quad,nz,dnz⟩

theorem common_exterior_points {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    ∃ E : Finset L,
      (denominator (D.gj 2)).natDegree-(267126-(denominator (D.gj 2)).natDegree)/2-23760≤E.card ∧
      (∀ x∈E, (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((pointFibre ((mapCPoly ι D.F).coeff 0) x).eval (exteriorOrdinate S x)=0) ∧
        taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
          monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0) := by
  obtain ⟨E,size,selected⟩ := common_exterior_points_with_unit S wf uniform regular
  refine ⟨E,size,?_⟩
  intro x hx
  obtain ⟨apart,froot,quad,nz,_⟩ := selected x hx
  exact ⟨apart,froot,quad,nz⟩

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end UnitOfExteriorNativePoints6407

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

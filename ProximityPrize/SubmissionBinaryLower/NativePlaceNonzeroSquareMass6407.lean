import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
set_option Elab.async false

-- merged module NativePlaceNonzeroSquarePlaces6407
section Merged_NativePlaceNonzeroSquarePlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4NonK B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)

noncomputable def squarePolarLowNodes (D : KerD45Data) : Finset L :=
  ((Finset.univ : Finset I).filter fun i => D.k i<2).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),fun _ _ h =>
      BinaryIRSProfile.domain.injective ((jK).injective h)⟩

noncomputable def squarePolarAllowance (D : KerD45Data) (x : L) : ℤ :=
  if x∈squarePolarLowNodes D then 1 else 0

private theorem nz (p : K[X]) (pn : p≠0) : ext (planeMap p)≠0 :=
  (_root_.map_ne_zero ext).mpr (fun z =>
    pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))

theorem extended_polynomial_order (x : L) (p : K[X]) :
    ord x (ext (planeMap p))=((p.map jK).rootMultiplicity x:ℤ) := by
  rw [show planeMap p=algebraMap K[X] E p from rfl,extend_algebraMap,ord_algebraMap]

theorem extended_constant_order (x : L) (c : K) : ord x (ext (planeMap (C c)))=0 := by
  rw [extended_polynomial_order,Polynomial.map_C,rootMultiplicity_C,Nat.cast_zero]

theorem extended_order_at_least (x : K) (z : E) (n : ℤ)
    (bound : z=0 ∨ n≤ord x z) :
    ext z=0 ∨ n≤ord (jK x) (ext z) := by
  by_cases h : z=0
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (ord_extend jK x z h ▸ bound.resolve_left h)

theorem square_polar_order_locator (x : L) :
    (∃ i : I, x=jK (BinaryIRSProfile.domain i)) → ord x (ext (planeMap Ndom))=1 := by
  rintro ⟨i,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,root,_⟩ := Ndom_decomp
  rw [extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective,root i,Nat.cast_one]

theorem square_polar_order_locator_exterior (x : L)
    (away : ¬∃ i : I, x=jK (BinaryIRSProfile.domain i)) :
    ord x (ext (planeMap Ndom))=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,root⟩ := Ndom_decomp
  rw [extended_polynomial_order,rootMultiplicity_eq_zero (mt (root x).mp away),Nat.cast_zero]

theorem polynomial_product_regular
    {D : KerD45Data} (S : KerD45Syzygy D) (a q : Fin 3) (p : K[X])
    (sq : p^2=(D.gj a*D.gj q).derivative) (x : L) :
    0≤ord x ((ext (planeMap p))^2*ext (planeValue S)) := by
  rw [←map_pow,←map_pow,sq,←map_mul,native_plane_wronskian_product,extended_polynomial_order]
  positivity

theorem coefficient_derivative_regular {D : KerD45Data} (S : KerD45Syzygy D)
    (a : Fin 3) (x : L) :
    0≤ord x (rationalDerivative (ext (planeMap (D.gj a))*ext (planeValue S))) := by
  rw [←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,extended_polynomial_order]
  positivity

private theorem sum_mul_order_at_least_one {a b u v : G} (x : L)
    (an : a≠0) (bn : b≠0) (aa : 0≤ord x a) (bb : 1≤ord x b)
    (cu : u=0 ∨ 2≤ord x u) (cv : v=0 ∨ 0≤ord x v) :
    a*u+b*v=0 ∨ 1≤ord x (a*u+b*v) := by
  by_cases un : u=0
  · rw [un,mul_zero,zero_add]
    by_cases vn : v=0
    · exact Or.inl (by rw [vn,mul_zero])
    · rw [ord_mul x bn vn]
      exact Or.inr (by have h := cv.resolve_left vn; omega)
  by_cases vn : v=0
  · rw [vn,mul_zero,add_zero,ord_mul x an un]
    exact Or.inr (by have h := cu.resolve_left un; omega)
  by_cases both : a*u+b*v=0
  · exact Or.inl both
  have min := min_le_ord_add x (mul_ne_zero an un) (mul_ne_zero bn vn) both
  rw [ord_mul x an un,ord_mul x bn vn] at min
  exact Or.inr ((le_min (by have h := cu.resolve_left un; omega) (by have h := cv.resolve_left vn; omega)).trans min)

/-- Every geometric finite polar pole has the native derivative charges,
with one extra unit only at the low original points. -/
theorem native_square_polar_place {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (cap : ∀ i,D.k i≤3) (x : L)
    (pole : ord x (ext d.polar)<0) :
    let σ := -ord x (ext d.polar)
    let θ := ord x (ext (planeMap q))
    let H := ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
    let low := squarePolarAllowance D x
    σ≤θ+low ∧ σ≤max 0 (-ord x (ext (planeValue S)))+low ∧
      (q.derivative≠0 → 2*(σ+θ)≤2*ord x (ext (planeMap q.derivative))+max 0 H+4*low) ∧
      (q.derivative=0 → 2*σ≤ord x (ext (planeMap (D.gj 2)))+3*low) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let Q := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let P := ext (planeMap p)
  let pol := ext d.polar
  let v := ext (planeValue S)
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let g := ext (planeMap (C d.gamma))*ext d.R
  let low := squarePolarAllowance D x
  change ord x pol<0 at pole
  have an : a≠0 := nz _ D.g2_ne_zero
  have bn' : b≠0 := nz _ bn
  have qn' : Q≠0 := nz _ qn
  have mn : M≠0 := nz _ (fun e => by have h := locator_degree; rw [e,natDegree_zero] at h; omega)
  have pn : pol≠0 := fun e => by rw [e,square_polar_ord_zero] at pole; omega
  have ln : lam≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have eq : pol=a*g^2 := by
    simpa only [pol,a,g,map_mul,map_pow] using congrArg ext d.polar_eq
  have line : Q*v+P=M*pol := by
    simpa only [Q,v,P,M,pol,map_add,map_mul] using congrArg ext d.line
  have ab : lam*(a*b)=M*Q^2 := by
    simpa only [lam,a,b,M,Q,map_mul,map_pow] using congrArg (fun p : K[X] => ext (planeMap p)) d.q_square
  have qd : rationalDerivative Q=ext (planeMap q.derivative) := by
    dsimp only [Q]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap]
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have hu : ord x lam=0 := extended_constant_order x _
  have dpol : rationalDerivative (pol/a/lam)=0 := by
    rw [eq,show a*g^2/a=g^2 by field_simp,rationalDerivative_div _ _ ln,
      rationalDerivative_square]
    have lc : rationalDerivative lam=0 := by
      dsimp only [lam]
      rw [rationalDerivative_extend,rationalDerivative_algebraMap,derivative_C,map_zero,map_zero]
    rw [lc,zero_mul,mul_zero,add_zero,zero_div]
  have flat : rationalDerivative Q=0 → rationalDerivative (a*pol/Q)=0 := by
    intro dq
    rw [eq,show a*(a*g^2)=(a*g)^2 by ring,rationalDerivative_div _ _ qn',
      rationalDerivative_square,dq,zero_mul,mul_zero,add_zero,zero_div]
  have aa : 0≤ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have qb : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have apply_rows {yy V PY : G} (lineY : Q*V+PY=M*pol) (Vy : V=v+yy)
      (yu : yy=0 ∨ ord x yy=0) (e : ℤ) (eDef : ord x M=e)
      (el : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
      (pv : PY=0 ∨ e-low≤ord x PY) (qv : Q^2*V=0 ∨ e-low≤ord x (Q^2*V))
      (pa : PY=0 ∨ e+1-2*low≤ord x PY)
      (ca : rationalDerivative (a*V)=0 ∨ 0≤ord x (rationalDerivative (a*V)))
      (cb : rationalDerivative (b*V)=0 ∨ 2*(e-low)≤ord x (rationalDerivative (b*V))) :
      -ord x pol≤ord x Q+low ∧ -ord x pol≤max 0 (-ord x v)+low ∧
        (q.derivative≠0 →
          2*(-ord x pol+ord x Q)≤2*ord x (ext (planeMap q.derivative))+
            max 0 (ord x b-ord x M)+4*low) ∧
        (q.derivative=0 → 2*(-ord x pol)≤ord x a+3*low) := by
    obtain ⟨u₁,u₂,u₃,u₄⟩ := square_polar_place_charge x an bn' qn' mn pn ln lineY ab Vy yu hu
      dpol flat (md.symm ▸ ln) (md.symm ▸ hu) e low eDef el aa qb pole pv qv pa ca cb
    rw [qd] at u₃ u₄
    exact ⟨u₁,u₂,fun h => by rw [eDef]; exact u₃ (nz _ h),
      fun h => u₄ (by rw [h,map_zero,map_zero])⟩
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have mo := square_polar_order_locator x ⟨i,ix⟩
    by_cases high : 2≤D.k i
    · have sl : low=0 := by
        unfold low squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨k,km,hx⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain k)=x at hx
        have ki := BinaryIRSProfile.domain.injective ((jK).injective (hx.trans ix))
        obtain h := (Finset.mem_filter.mp km).2
        rw [ki] at h
        omega
      let y := D.y i
      let yy := ext (planeMap (C y))
      let V := v+yy
      let Py := ext (planeMap (p+q*C y))
      have Ly : Q*V+Py=M*pol := by
        unfold V Py yy
        simp only [map_add,map_mul]
        linear_combination line+(Q*(ext (planeMap (C y))))*CharTwo.two_eq_zero (R:=G)
      have poleK : ord (BinaryIRSProfile.domain i) d.polar<0 := by
        have p0 : d.polar≠0 := fun e => pn (by dsimp only [pol]; rw [e,map_zero])
        have hp : ord x (ext d.polar)<0 := pole
        rwa [ix,ord_extend jK _ _ p0] at hp
      have pm := native_high_shifted_p_order_at_pole d qn p2 q2 r2 i high (cap i) poleK
      have pa : Py=0 ∨ 2≤ord x Py := by
        rw [ix]
        apply extended_order_at_least _ _ 2
        exact pm.imp (by intro h; rw [h,map_zero]) (by intro h; rw [ord_algebraMap]; exact_mod_cast h)
      obtain ⟨aC,bC⟩ := native_high_shifted_contacts S i (cap i)
      have aC' : rationalDerivative (a*V)=0 ∨ 0≤ord x (rationalDerivative (a*V)) := by
        unfold a V v yy
        rw [←map_add,←map_mul,rationalDerivative_extend,ix]
        exact extended_order_at_least _ _ 0 (aC.imp_right ((by positivity : (0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·))
      have bC' : rationalDerivative (b*V)=0 ∨ 2≤ord x (rationalDerivative (b*V)) := by
        unfold b V v yy
        rw [←map_add,←map_mul,rationalDerivative_extend,ix]
        have two : (2:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bC.imp_right (two.trans ·))
      have bs : 1≤ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have rz := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site (D:=D) i high)
        omega
      have QV : Q^2*V=a*rationalDerivative (b*V)+b*rationalDerivative (a*V) := by
        unfold Q V v yy a b
        rw [←map_add,←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_extend,
          ←map_pow,←map_mul,←map_mul,←map_mul,←map_add]
        exact congrArg ext (native_square_plane_q_product S q q2 y)
      have qv := sum_mul_order_at_least_one x an bn' aa bs bC' aC'
      rw [←QV] at qv
      exact apply_rows Ly rfl (Or.inr (extended_constant_order x _)) 1 mo (Or.inr ⟨rfl,Or.inl sl⟩)
        (pa.imp_right (by rw [sl]; omega)) (qv.imp_right (by rw [sl]; omega))
        (pa.imp_right (by rw [sl]; omega)) aC' (bC'.imp_right (by rw [sl]; omega))
    · have sl : low=1 := by
        unfold low squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      have pm : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
      exact apply_rows (yy:=0) (V:=v) line (add_zero v).symm (Or.inl rfl)
        1 mo (Or.inr ⟨rfl,Or.inr sl⟩)
        (Or.inr (by rw [sl]; omega))
        (Or.inr (by rw [sl]; exact polynomial_product_regular S 2 1 q q2 x))
        (Or.inr (by rw [sl]; omega))
        (Or.inr (coefficient_derivative_regular S 2 x))
        (Or.inr (by rw [sl]; exact coefficient_derivative_regular S 1 x))
  · have mo := square_polar_order_locator_exterior x loc
    have sl : low=0 := by
      unfold low squarePolarAllowance
      apply if_neg
      intro hx
      obtain ⟨i,_,hx⟩ := Finset.mem_map.mp hx
      exact loc ⟨i,hx.symm⟩
    have pm : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
    have pa : P=0 ∨ 1≤ord x P := by
      by_cases ps : P=0
      · exact Or.inl ps
      obtain ⟨vn,vo⟩ := polar_line_order x qn' mn pn line (Or.inr (by rw [mo]; omega))
      have reg : 0≤ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
      rw [ord_mul x (pow_ne_zero _ ps) vn,ord_pow x ps,vo,mo] at reg
      exact Or.inr (by omega)
    exact apply_rows (yy:=0) (V:=v) line (add_zero v).symm (Or.inl rfl)
      0 mo (Or.inl ⟨rfl,sl⟩)
      (Or.inr (by rw [sl]; omega))
      (Or.inr (by rw [sl]; exact polynomial_product_regular S 2 1 q q2 x))
      (pa.imp_right (by rw [sl]; omega))
      (Or.inr (coefficient_derivative_regular S 2 x))
      (Or.inr (by rw [sl]; exact coefficient_derivative_regular S 1 x))


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquarePlaces6407

-- merged module NativePlaceNonzeroSquareMass6407
section Merged_NativePlaceNonzeroSquareMass6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)

noncomputable def nativeSquarePolarMass {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (d : NativeNonzeroSquareData S p q r) : ℕ :=
  (ratModel (ext d.polar)).denom.natDegree

theorem squarePolarLowNodes_card (D : KerD45Data) : (squarePolarLowNodes D).card=D.n0+D.n1 := by
  unfold squarePolarLowNodes
  rw [Finset.card_map]
  let z := (Finset.univ : Finset I).filter (fun i => D.k i=0)
  let o := (Finset.univ : Finset I).filter (fun i => D.k i=1)
  have eq : (Finset.univ.filter fun i => D.k i<2)=z∪o := by
    ext i
    simp only [z,o,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have dis : Disjoint z o := by
    apply Finset.disjoint_left.mpr
    intro i iz io
    have hz := (Finset.mem_filter.mp iz).2
    have ho := (Finset.mem_filter.mp io).2
    omega
  rw [eq,Finset.card_union_of_disjoint dis]
  have z0 : z.card=D.n0 := by unfold n0; rfl
  have o1 : o.card=D.n1 := by unfold n1; rfl
  rw [z0,o1]

theorem sum_allowance_le (D : KerD45Data) (S : Finset L) :
    (∑ x∈S,squarePolarAllowance D x)≤((D.n0+D.n1:ℕ):ℤ) := by
  unfold squarePolarAllowance
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  rw [←squarePolarLowNodes_card D]
  exact_mod_cast Finset.card_le_card (show S.filter (·∈squarePolarLowNodes D)⊆squarePolarLowNodes D from
    fun x hx => (Finset.mem_filter.mp hx).2)

private theorem polynomial_order (x : L) (p : K[X]) :
    ord x (ext (planeMap p))=((p.map jK).rootMultiplicity x:ℤ) := by
  rw [show planeMap p=algebraMap K[X] _ p from rfl,extend_algebraMap,ord_algebraMap]

private theorem sum_polynomial_order_le (S : Finset L) (p : K[X]) :
    (∑ x∈S,ord x (ext (planeMap p)))≤(p.natDegree:ℤ) := by
  simp only [polynomial_order,←Nat.cast_sum]
  exact_mod_cast (sum_multiplicities_le_degree (p.map jK) S).trans_eq
    (natDegree_map_eq_of_injective (jK).injective _)

private theorem max_middle_order_le (D : KerD45Data) (bn : D.gj 1≠0) (S : Finset L) :
    (∑ x∈S,max 0 (ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))))≤
      ((D.gj 1).natDegree:ℤ)-2097152+((D.n0+D.n1:ℕ):ℤ) := by
  let B := (D.gj 1).map jK
  let M := Ndom.map jK
  let U := S∪(B.roots.toFinset∪M.roots.toFinset)
  let H (x : L) := ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  have point (x : L) : max 0 (H x)≤H x+squarePolarAllowance D x := by
    unfold H
    by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
    · obtain ⟨i,ix⟩ := loc
      have mo := square_polar_order_locator x ⟨i,ix⟩
      rw [mo,ix,polynomial_order,←eq_rootMultiplicity_map (jK).injective]
      by_cases high : 2≤D.k i
      · have pos := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site (D:=D) i high)
        have al : 0≤squarePolarAllowance D (jK (BinaryIRSProfile.domain i)) := by
          unfold squarePolarAllowance
          split <;> omega
        rw [max_eq_right (by omega)]
        omega
      · have al : squarePolarAllowance D (jK (BinaryIRSProfile.domain i))=1 := by
          unfold squarePolarAllowance
          apply if_pos
          exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩
        rw [al]
        have nonneg : 0≤((D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) := by positivity
        rcases le_total (((D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)-1) 0 with h|h
        · rw [max_eq_left h]; omega
        · rw [max_eq_right h]; omega
    · rw [square_polar_order_locator_exterior x loc,sub_zero,polynomial_order,
        max_eq_right (by positivity)]
      unfold squarePolarAllowance
      split <;> omega
  have coverB : B.roots.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_right
  have coverM : M.roots.toFinset⊆U := Finset.subset_union_right.trans Finset.subset_union_right
  have hU : (∑ x∈U,H x)=((D.gj 1).natDegree:ℤ)-2097152 := by
    simp only [H,polynomial_order,Finset.sum_sub_distrib,←Nat.cast_sum]
    rw [sum_multiplicities_eq_degree _ _ coverB,sum_multiplicities_eq_degree _ _ coverM,
      natDegree_map_eq_of_injective (jK).injective,natDegree_map_eq_of_injective (jK).injective,
      locator_degree]
    rfl
  have b := Finset.sum_le_sum (s:=U) (fun x _ => point x)
  rw [Finset.sum_add_distrib,hU] at b
  have a := sum_allowance_le D U
  change (∑ x∈S,max 0 (H x))≤_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (s:=S) (t:=U) Finset.subset_union_left
    (fun x _ _ => le_max_left _ _)).trans (b.trans (by omega))

/-- Summation of the native polar pole rows over the geometric denominator
support, keeping the derivative-zero and nonzero alternatives exact. -/
theorem native_square_polar_mass {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (cap : ∀ i,D.k i≤3) :
    let Δ : ℤ := nativeSquarePolarMass d
    let low : ℤ := (D.n0+D.n1:ℕ)
    let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
    Δ≤(q.natDegree:ℤ)+low ∧
    Δ≤((ratModel (ext (planeValue S))).denom.natDegree:ℤ)+low ∧
    (q.derivative≠0 → 4*Δ≤2*(q.natDegree:ℤ)+h+7*low) ∧
    (q.derivative=0 → 2*Δ≤((D.gj 2).natDegree:ℤ)+3*low) := by
  dsimp only
  let P := ext d.polar
  let V := ext (planeValue S)
  let T := (ratModel P).denom.roots.toFinset
  let σ (x : L) := -ord x P
  let θ (x : L) := ord x (ext (planeMap q))
  let H (x : L) := ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  let l (x : L) := squarePolarAllowance D x
  have sp (x : L) (mem : x∈T) : 0<σ x := by
    have e := (mem_roots (ratModel P).denom_ne_zero).mp (Multiset.mem_toFinset.mp mem)
    have p := (rootMultiplicity_pos (ratModel P).denom_ne_zero).mpr e
    rw [←neg_ord_eq_denom_mult] at p
    unfold σ
    omega
  have total : (∑ x∈T,σ x)=(nativeSquarePolarMass d:ℤ) := by
    change (∑ x∈T,σ x)=((ratModel P).denom.natDegree:ℤ)
    rw [←sum_neg_ord_eq_denom_degree P T Finset.Subset.rfl,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun x h => (Int.toNat_of_nonneg (sp x h).le).symm)
  have place (x : L) (h : x∈T) :=
    native_square_polar_place d bn qn p2 q2 r2 cap x (by
      have e := sp x h
      change 0 < -ord x P at e
      exact neg_pos.mp e)
  have Q := sum_polynomial_order_le T q
  have LD := sum_allowance_le D T
  have leQ : (∑ x∈T,σ x)≤(∑ x∈T,θ x)+(∑ x∈T,l x) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x hx => (place x hx).1)
  have dV : (∑ x∈T, max 0 (-ord x V))≤((ratModel V).denom.natDegree:ℤ) := by
    rw [←show ∑ x∈T,(((-ord x V).toNat:ℕ):ℤ)=∑ x∈T,max 0 (-ord x V) by
      apply Finset.sum_congr rfl
      intro x _
      omega,←Nat.cast_sum]
    exact_mod_cast sum_neg_ord_le_denom_degree V T
  have leV : (∑ x∈T,σ x)≤(∑ x∈T,max 0 (-ord x V))+(∑ x∈T,l x) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x hx => (place x hx).2.1)
  change (∑ x∈T,θ x)≤q.natDegree at Q
  change (∑ x∈T,l x)≤((D.n0+D.n1:ℕ):ℤ) at LD
  rw [total] at leQ leV
  refine ⟨leQ.trans (add_le_add Q LD),leV.trans (add_le_add dV LD),?_,?_⟩
  · intro qd
    have lob := max_middle_order_le D bn T
    change (∑ x∈T,max 0 (H x))≤_ at lob
    have qDb := sum_polynomial_order_le T q.derivative
    have dd := natDegree_derivative_le q
    have row := Finset.sum_le_sum (s:=T) (fun x hx => (place x hx).2.2.1 qd)
    change (∑ x∈T,2*(σ x+θ x))≤
      ∑ x∈T,(2*ord x (ext (planeMap q.derivative))+max 0 (H x)+4*l x) at row
    rw [←Finset.mul_sum,Finset.sum_add_distrib,total,Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at row
    omega
  · intro qd
    have ad := sum_polynomial_order_le T (D.gj 2)
    have row := Finset.sum_le_sum (s:=T) (fun x hx => (place x hx).2.2.2 qd)
    change (∑ x∈T,2*σ x)≤∑ x∈T,(ord x (ext (planeMap (D.gj 2)))+3*l x) at row
    rw [←Finset.mul_sum,total,Finset.sum_add_distrib,←Finset.mul_sum] at row
    omega

private theorem square_determinant_root_at_high {D : KerD45Data}
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (i : I) (hi : 2≤D.k i) :
    (p^2+q*r).eval (BinaryIRSProfile.domain i)=0 := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  obtain ⟨u,v⟩ := native_high_shifted_wronskian_orders i hi p q r p2 q2 r2
  have eval0 (b : K[X]) (c : b=0 ∨ 1≤b.rootMultiplicity x) : b.eval x=0 := by
    by_cases z : b=0
    · rw [z,eval_zero]
    exact (rootMultiplicity_pos z).mp (by have e := c.resolve_left z; omega)
  have pd : (p+q*C y).eval x=0 := eval0 _ u
  have rd : (r+q*(C y)^2).eval x=0 := eval0 _ v
  rw [eval_add,eval_mul,eval_C] at pd
  rw [eval_add,eval_mul,eval_pow,eval_C] at rd
  change (p^2+q*r).eval x=0
  rw [eval_add,eval_pow,eval_mul]
  have hv := congrArg (fun a : K => a^2) pd
  rw [add_pow_char _ _ 2,mul_pow,zero_pow (by decide : (2:ℕ)≠0)] at hv
  linear_combination hv+(q.eval x)*rd-((q.eval x)^2*y^2)*CharTwo.two_eq_zero (R:=K)

private theorem square_determinant_finite_pole_bound {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (d : NativeNonzeroSquareData S p q r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L) :
    max 0 (-ord x (ext d.determinant))≤squarePolarAllowance D x := by
  let M := ext (planeMap Ndom)
  let k := ext d.determinant
  let f := p^2+q*r
  have mn : M≠0 := by
    intro h
    have n := (ext).injective (h.trans (map_zero ext).symm)
    have m : Ndom=0 := (IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa [planeMap] using n)
    have g := locator_degree
    rw [m,natDegree_zero] at g
    omega
  have det : ext (planeMap f)=M^2*k^2 := by
    simpa only [M,k,f,map_add,map_mul,map_pow] using congrArg ext d.determinant_sq
  have nn : 0≤squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
  change max 0 (-ord x k)≤squarePolarAllowance D x
  by_cases kk : k=0
  · rw [kk,square_polar_ord_zero,neg_zero,max_self]
    exact nn
  have row := congrArg (ord x) det
  rw [polynomial_order,ord_mul x (pow_ne_zero _ mn) (pow_ne_zero _ kk),
    ord_pow x mn,ord_pow x kk] at row
  have lo : 0≤((f.map jK).rootMultiplicity x:ℤ) := by positivity
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    rw [mo] at row
    by_cases hi : 2≤D.k i
    · have fn : f≠0 := fun z => mul_ne_zero (pow_ne_zero _ mn) (pow_ne_zero _ kk)
        (by rw [←det,z,map_zero,map_zero])
      have fp : 0<f.rootMultiplicity (BinaryIRSProfile.domain i) :=
        (rootMultiplicity_pos fn).mpr (square_determinant_root_at_high p q r p2 q2 r2 i hi)
      rw [show ((f.map jK).rootMultiplicity x:ℤ)=f.rootMultiplicity (BinaryIRSProfile.domain i) by
        rw [ix,←eq_rootMultiplicity_map (jK).injective]] at row
      rw [max_eq_left (by omega)]
      exact nn
    · have al : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      rw [al]
      exact max_le (by decide) (by omega)
  · have mo : ord x M=0 := square_polar_order_locator_exterior x loc
    rw [mo] at row
    rw [max_eq_left (by omega)]
    exact nn

private theorem sum_pole_cost_le (S : Finset L) (v : G) :
    (∑ x∈S,max 0 (-ord x v))≤((ratModel v).denom.natDegree:ℤ) := by
  rw [←show ∑ x∈S,(((-ord x v).toNat:ℕ):ℤ)=∑ x∈S,max 0 (-ord x v) by
    apply Finset.sum_congr rfl
    intro x _
    omega,←Nat.cast_sum]
  exact_mod_cast sum_neg_ord_le_denom_degree v S

private theorem sum_pole_cost_eq (S : Finset L) (v : G)
    (cov : (ratModel v).denom.roots.toFinset⊆S) :
    (∑ x∈S,max 0 (-ord x v))=((ratModel v).denom.natDegree:ℤ) := by
  rw [←show ∑ x∈S,(((-ord x v).toNat:ℕ):ℤ)=∑ x∈S,max 0 (-ord x v) by
    apply Finset.sum_congr rfl
    intro x _
    omega,←Nat.cast_sum]
  exact_mod_cast sum_neg_ord_eq_denom_degree v S cov

private theorem pole_cost_add (x : L) (a b : G) (hn : a+b≠0) :
    max 0 (-ord x (a+b))≤max 0 (-ord x a)+max 0 (-ord x b) := by
  by_cases an : a=0
  · rw [an,zero_add,square_polar_ord_zero,neg_zero,max_self,zero_add]
  by_cases bn : b=0
  · rw [bn,add_zero,square_polar_ord_zero,neg_zero,max_self,add_zero]
  have o := min_le_ord_add x an bn hn
  have u := le_max_left (0:ℤ) (-ord x a)
  have v := le_max_left (0:ℤ) (-ord x b)
  have A := le_max_right (0:ℤ) (-ord x a)
  have B := le_max_right (0:ℤ) (-ord x b)
  rcases le_total (ord x a) (ord x b) with h|h
  · rw [min_eq_left h] at o
    exact max_le (by omega) (by omega)
  · rw [min_eq_right h] at o
    exact max_le (by omega) (by omega)

noncomputable def nativeSquarePolarLow {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) : ℤ :=
  ∑ x ∈ (ratModel (ext d.polar)).denom.roots.toFinset, squarePolarAllowance D x

private theorem pole_cost_max (x : L) (a b : G) (hn : a+b≠0) :
    max 0 (-ord x (a+b)) ≤ max (max 0 (-ord x a)) (max 0 (-ord x b)) := by
  by_cases an : a=0
  · rw [an,zero_add]; exact le_max_right _ _
  by_cases bn : b=0
  · rw [bn,add_zero]; exact le_max_left _ _
  have h := min_le_ord_add x an bn hn
  omega

/-- The nonzero companion qT can have poles only from the polar and the
low-node determinant. This yields its true signed degree bound. -/
theorem native_square_companion_degree {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    -(nativeSquarePolarMass d:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤spatialDegree (planeMap q*d.T) := by
  let u := planeMap q*d.T
  let U := ext u
  let k := ext d.determinant
  let v := ext d.polar
  let T := (ratModel U).denom.roots.toFinset
  have un : u≠0 := mul_ne_zero (fun z => qn ((IsFractionRing.injective K[X] (FractionRing K[X]))
    (by simpa [planeMap] using z))) d.T_ne
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr un
  have sum : U=k+v := by
    unfold U k v u
    rw [d.determinant_eq,map_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have cost (x : L) : max 0 (-ord x U)≤max 0 (-ord x v)+squarePolarAllowance D x := by
    have n := pole_cost_add x k v (sum ▸ Un)
    rw [←sum] at n
    have m := square_determinant_finite_pole_bound d p2 q2 r2 x
    change max 0 (-ord x k)≤squarePolarAllowance D x at m
    linarith only [n,m]
  have h := Finset.sum_le_sum (s:=T) (fun x _ => cost x)
  rw [Finset.sum_add_distrib,sum_pole_cost_eq T U Finset.Subset.rfl] at h
  have y := sum_allowance_le D T
  have z := sum_pole_cost_le T v
  change (∑ x∈T,max 0 (-ord x v))≤(nativeSquarePolarMass d:ℤ) at z
  change -(nativeSquarePolarMass d:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤spatialDegree u
  rw [←spatialDegree_extend jK u un]
  change _≤((ratModel U).num.natDegree:ℤ)-(ratModel U).denom.natDegree
  have nonneg : 0≤((ratModel U).num.natDegree:ℤ) := by positivity
  omega

theorem native_square_companion_overlap {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    nativeSquarePolarLow d-(nativeSquarePolarMass d:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤spatialDegree (planeMap q*d.T) := by
  let u := planeMap q*d.T
  let U := ext u
  let k := ext d.determinant
  let v := ext d.polar
  let V := (ratModel v).denom.roots.toFinset
  let T := (ratModel U).denom.roots.toFinset ∪ V
  have un : u≠0 := mul_ne_zero (fun z => qn ((IsFractionRing.injective K[X] (FractionRing K[X]))
    (by simpa [planeMap] using z))) d.T_ne
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr un
  have sum : U=k+v := by
    unfold U k v u
    rw [d.determinant_eq,map_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  let l := squarePolarAllowance D
  have hx (x : L) : max 0 (-ord x U) + (if x ∈ V then l x else 0) ≤ max 0 (-ord x v) + l x := by
    have bound := square_determinant_finite_pole_bound d p2 q2 r2 x
    change max 0 (-ord x k) ≤ l x at bound
    have mx := pole_cost_max x k v (sum ▸ Un)
    rw [←sum] at mx
    have llo : 0≤l x := by unfold l squarePolarAllowance; split <;> decide
    by_cases mem : x∈V
    · rw [if_pos mem]
      have pos := (mem_roots (ratModel v).denom_ne_zero).mp (Multiset.mem_toFinset.mp mem)
      have mult := (rootMultiplicity_pos (ratModel v).denom_ne_zero).mpr pos
      have vp : 0 < -ord x v := by
        rw [← neg_ord_eq_denom_mult] at mult
        omega
      have lhi : l x≤1 := by unfold l squarePolarAllowance; split <;> decide
      omega
    · rw [if_neg mem]; omega
  have h := Finset.sum_le_sum (s:=T) (fun x _ => hx x)
  have vt : V ⊆ T := Finset.subset_union_right
  have ut : (ratModel U).denom.roots.toFinset ⊆ T := Finset.subset_union_left
  have inside : (∑ x∈T,if x∈V then l x else 0) = nativeSquarePolarLow d := by
    rw [←Finset.sum_filter]
    have eq : T.filter (·∈V) = V := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨vt h,h⟩⟩
    rw [eq]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,inside,sum_pole_cost_eq T U ut,
    sum_pole_cost_eq T v vt] at h
  have al := sum_allowance_le D T
  change (∑ x∈T,l x)≤((D.n0+D.n1:ℕ):ℤ) at al
  change nativeSquarePolarLow d-(nativeSquarePolarMass d:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤spatialDegree u
  rw [←spatialDegree_extend jK u un]
  change _≤((ratModel U).num.natDegree:ℤ)-(ratModel U).denom.natDegree
  have mass : ((ratModel v).denom.natDegree:ℤ) = (nativeSquarePolarMass d:ℤ) := rfl
  have nonneg : 0≤((ratModel U).num.natDegree:ℤ) := by positivity
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquareMass6407

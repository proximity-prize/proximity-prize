import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareDegree6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407

-- Source unit SquareProjection6430.lean
section UnitOfSquareProjection6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Square6430

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
section NativeGlobal311

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom ≠ 0 := nz _ (fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega)

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un


def BetaObjective (D : KerD45Data) : Prop :=
    261244000000 < 1000000*((D.W_F:ℤ)-5242874)+1915500*(D.n0:ℤ)+956700*(D.n1:ℤ)-
      964400*(D.n3:ℤ)-175100*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)

private theorem project (t k e l n m v z : ℤ) (hn : 0≤n) (hm : 0≤m) (hv : 0≤v)
    (hw : t+2*(n+m)<469000) (hz : z≤t) (hl : l=n+m) (first : 6*v≤k+e+4*l)
    (second : 5*v+z≤k+e+5*l) (upper : k+e≤4*t-1048576)
    (third : 6*v≤e+2*t+2*l) (odd : 5*v+z≤e+2*t+3*l) (noCross : 1000000*t+2501795*n+1250811*m-1061750*v-56231*z < 284650*1000000)
    (noLead : 1000000*t+2486881*n+1243338*m-1104114*v-63521*z < 281376*1000000)
    (cap : k+e≤6*t+2*l-2097152 ∨ e≤2*t-1048576) :
    261244000000 < 1000000*t+1915500*n+956700*m-964400*v-175100*z := by
  rcases cap with c|c <;> linarith

private theorem upper {D : KerD45Data} (S : KerD45Syzygy D)
    (q r : K[X]) (qn : q≠0) (un : nativeShiftedQuotient S q r≠0)
    (capr : (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
    (capq : (q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
    (epcap : max 0 (spatialDegree (planeValue S)-wY)≤1048576)
    (k l : ℤ) (kl : -2*l≤k)
    (kcap : k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)) :
    k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤4*((D.W_F:ℤ)-5242874)-1048576 ∧
    (k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
     spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤2*((D.W_F:ℤ)-5242874)-1048576) := by
  let v := planeValue S
  let p := planeMap r+planeMap q*v^2
  have pn : p≠0 := fun z => un (by change p/(planeMap Ndom)^2=0; rw [z,zero_div])
  have de : spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
      (q.natDegree:ℤ)+spatialDegree p-4194304 := by
    rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
    change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
    rw [spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
    norm_num
    ring
  rw [de]
  have nn : (wY:ℤ)=1048575 := by decide
  have hp : spatialDegree p≤r.natDegree ∨
      spatialDegree p≤q.natDegree+2*spatialDegree v := by
    by_cases vn : v=0
    · left
      unfold p
      rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
    · have h := spatialDegree_add_le pn
      change spatialDegree p≤max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
      rw [spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
        spatialDegree_algebraMap,spatialDegree_pow vn] at h
      exact le_max_iff.mp h
  rcases hp with first|second
  · have ep := le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
    refine ⟨?_, Or.inr ?_⟩ <;> linarith only [kcap,first,capr,capq,nn,ep]
  · have ep := le_max_right (0:ℤ) (spatialDegree v-wY)
    change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
    change max 0 (spatialDegree v-wY)≤1048576 at epcap
    refine ⟨?_, Or.inl ?_⟩ <;> linarith only [second,capq,kcap,ep,epcap,nn,kl]

theorem nonzero_square_objective {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData s p q r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (cap : ∀ i, D.k i ≤ 3)
    (zcap : (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree ≤ D.W_F+1-5242875)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
    CrossObjective6430 D ∨ BetaObjective D := by
  let a := planeMap (D.gj 2)
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let Q := planeMap q
  let lead := ((D.gj 2).map jK).roots.toFinset
  let set := (support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
      (support (ext a) ∪ (lead ∪ alphaThreeSites D))
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cs : support (ext k) ∪ support (ext u) ⊆ set :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have ks := sum_extension k kn set (Finset.subset_union_left.trans cs)
  have us := sum_extension u un set (Finset.subset_union_right.trans cs)
  have qs := sum_extension Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
  have co : lead ∪ alphaThreeSites D ⊆ set :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have three := sum_three_credit D cap set (Finset.subset_union_right.trans co)
  have slots := sum_allowance_le D set
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      (Finset.subset_union_left.trans co)
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a]
    rw [extended_polynomial_order]; omega
  have row (x : L) := square_places d p0 bn qn p2 q2 r2 cap primitive x
  have h := Finset.sum_le_sum (s:=set) (fun x _ => (row x).1)
  have h₂ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.1)
  have h₃ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.2.1)
  have h₄ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.2.2)
  change (∑ x∈set, 6*alphaThreeCredit D x) ≤
    ∑ x∈set, (ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x) at h
  change (∑ x∈set, (5*alphaThreeCredit D x+odd x)) ≤
    ∑ x∈set, (ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*squarePolarAllowance D x) at h₂
  change (∑ x∈set, 6*alphaThreeCredit D x) ≤
    ∑ x∈set, (ord x (ext u)+3*ord x (ext Q)+2*squarePolarAllowance D x) at h₃
  change (∑ x∈set, (5*alphaThreeCredit D x+odd x)) ≤
    ∑ x∈set, (ord x (ext u)+3*ord x (ext Q)+3*squarePolarAllowance D x) at h₄
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
  let t := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  have w : (wY:ℤ)=1048575 := by decide
  have kc : spatialDegree k+ε+5≤2*t := by
    have hk := native_wronskian_quotient_cap s kn p2 q2 r2
    change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
    unfold t; linarith only [hk]
  have ep : ε≤1048576 := by
    have hk : -2*((D.n0+D.n1:ℕ):ℤ)≤spatialDegree k := native_determinant_degree_lower s p q r p2 q2 r2
    change D.W_F+1-5242875+2*(D.n0+D.n1)<469000 at width
    unfold t at kc
    clear * - kc hk width; omega
  have qc : (q.natDegree:ℤ)≤t := by
    have hq := native_square_middle_q_degree bn qn d.q_square
    have ha := D.natDegree_gj_le 2
    have hb := D.natDegree_gj_le 1
    have lo := D.hWF_lo
    change 5242875≤D.W_F+1 at lo
    change (D.gj 2).natDegree≤D.W_F+1-5242875 at ha
    change (D.gj 1).natDegree≤D.W_F+1-3145725 at hb
    unfold t; clear * - hq ha hb lo; omega
  have hi := upper s q r qn un (native_r_wronskian_degree_cap s r r2) qc ep
    (spatialDegree k) l (native_determinant_degree_lower s p q r p2 q2 r2) kc
  have hu : spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1048576 := by
    rw [spatialDegree_mul (nz _ qn) un] at hi; exact hi.1
  change (∑ x∈set,squarePolarAllowance D x)≤l at slots
  rw [spatialDegree_mul (nz _ qn) un] at hi
  have ql : spatialDegree Q ≤ t := by unfold Q; rw [spatialDegree_algebraMap]; exact qc
  have hz : z ≤ t := by
    have lo := D.hWF_lo
    change 5242875 ≤ D.W_F+1 at lo
    unfold z t; clear * - zcap lo; omega
  by_cases matchCross : 284650*1000000 ≤ 1000000*t+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
      1061750*(D.n3:ℤ)-56231*z
  · exact Or.inl (Or.inl matchCross)
  by_cases matchLead : 281376*1000000 ≤ 1000000*t+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-1104114*(D.n3:ℤ)-63521*z
  · exact Or.inl (Or.inr (Or.inl matchLead))
  right
  exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z
    (by positivity) (by positivity) (by positivity)
    (by unfold t; norm_num [wY] at width; omega) hz (by simp [l])
    (by linarith only [h,slots]) (by linarith only [h₂,slots]) hu (by linarith only [h₃,slots,ql]) (by linarith only [h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) hi.2

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430
end UnitOfSquareProjection6430

-- Source unit TotalDegreeCount6407.lean
section UnitOfTotalDegreeCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open B6401QuotInterp B6402SeedCoordinates
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def spatialWidth (w W s J k r i : ℕ) : ℕ :=
  let charge := k*(w-1)+r*w+2*i*w
  if k+r≤s ∧ k+r+2*i≤J ∧ charge≤W then (W-charge)/2+1 else 0

theorem spatialWidth_iff (w W s J k r i x : ℕ) :
    x<spatialWidth w W s J k r i ↔
      k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w+2*x≤W := by
  unfold spatialWidth
  dsimp only
  split_ifs with h
  · obtain ⟨hs,hj,hw⟩ := h
    simp only [hs,hj,true_and]
    omega
  · constructor
    · intro
      omega
    · rintro ⟨hs,hj,hw⟩
      exact (h ⟨hs,hj,by omega⟩).elim

abbrev Book (w W s q T J : ℕ) :=
  Σ k : Fin (s+1),Σ r : Fin 2,Σ i : Fin (J/2+1),
    Fin (spatialWidth w W s J k.val r.val i.val) × Fin (T+1-q*(k.val+r.val+2*i.val))

noncomputable def bookEquiv (w W s q T J : ℕ) (hw : 0<w) :
    TotalSlots w W s q T J ≃ Book w W s q T J where
  toFun a := by
    obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩ := a
    obtain ⟨hr,hs,hw'⟩ := (mem_kerDIdxFinset_iff w W s hw k r i x).mp mem
    have hj : k+r+2*i≤J := by change 2*i+r+k≤J at cap; omega
    have castZ : z.val<T+1-q*(k+r+2*i) := by
      have zr := z.isLt
      change z.val<T+1-q*(2*i+r+k) at zr
      rwa [show k+r+2*i=2*i+r+k by omega]
    exact ⟨⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩,
      ⟨⟨x,(spatialWidth_iff w W s J k r i x).mpr ⟨hs,hj,hw'⟩⟩,⟨z.val,castZ⟩⟩⟩
  invFun a := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩ := a
    have hh : x<spatialWidth w W s J k r i := hx
    obtain ⟨hs,hj,hw'⟩ := (spatialWidth_iff w W s J k r i x).mp hh
    let e : KerDIdx w W s := ⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s hw _ _ _ _).mpr ⟨hr,hs,hw'⟩⟩
    have hz' : z<width q T e := by
      change z<T+1-q*(k+r+2*i) at hz
      change z<T+1-q*(2*i+r+k)
      rwa [show 2*i+r+k=k+r+2*i by omega]
    have grade' : grade e.val≤J := by change 2*i+r+k≤J; omega
    exact ⟨⟨e,⟨z,hz'⟩⟩,grade'⟩
  left_inv a := by
    obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩ := a
    rfl
  right_inv a := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩ := a
    rfl

def volume (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    spatialWidth w W s J k r i

def moment (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    spatialWidth w W s J k r i*(k+r+2*i)

private theorem convert_ranges (s J : ℕ) (f : ℕ→ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

theorem totalSlots_card (w W s q T J : ℕ) (hw : 0<w) (room : q*J≤T+1) :
    Fintype.card (TotalSlots w W s q T J)+q*moment w W s J=(T+1)*volume w W s J := by
  rw [Fintype.card_congr (bookEquiv w W s q T J hw)]
  simp only [Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [convert_ranges s J (fun k r i => spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))]
  unfold moment volume
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  let v := spatialWidth w W s J k r i
  by_cases vn : v=0
  · simp [v] at vn
    simp [vn]
  have g : k+r+2*i≤J :=
    ((spatialWidth_iff w W s J k r i 0).mp (Nat.pos_of_ne_zero vn)).2.1
  have t : q*(k+r+2*i)≤T+1 := (Nat.mul_le_mul_left _ g).trans room
  change v*(T+1-q*(k+r+2*i))+q*(v*(k+r+2*i))=(T+1)*v
  rw [show q*(v*(k+r+2*i))=v*(q*(k+r+2*i)) by ring,←mul_add,Nat.sub_add_cancel t,mul_comm]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end UnitOfTotalDegreeCount6407

-- Source unit MixedTotalSlotBounds6407.lean
section UnitOfMixedTotalSlotBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

theorem mixed_convert_ranges (s J : ℕ) (f : ℕ→ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

/-- A rectangular total-degree block, with the full unrounded spatial
width at each grading index. The correction is 1 for a lower bound
on twice the actual width and 2 for an upper bound. -/
def linearDimension (w W s q T J correction : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
    if k+r≤s ∧ k+r+2*i≤J then
      (W-(k*(w-1)+r*w+2*i*w)+correction)*(T+1-q*(k+r+2*i))
    else 0

theorem linearDimension_bounds (w W s q T J : ℕ) (hw : 0<w) (room : w*J≤W) :
    linearDimension w W s q T J 1 ≤ 2*Fintype.card (TotalSlots w W s q T J) ∧
    2*Fintype.card (TotalSlots w W s q T J) ≤ linearDimension w W s q T J 2 := by
  classical
  have eq : Fintype.card (TotalSlots w W s q T J) =
      ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
        spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)) := by
    rw [Fintype.card_congr (bookEquiv w W s q T J hw)]
    simp only [Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    exact mixed_convert_ranges s J (fun k r i => spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))
  rw [eq]
  simp only [linearDimension,Finset.mul_sum]
  have bounds (k r i : ℕ) :
      (if k+r≤s ∧ k+r+2*i≤J then
        (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0) ≤
          2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ∧
      2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ≤
      (if k+r≤s ∧ k+r+2*i≤J then
        (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0) := by
    by_cases valid : k+r≤s ∧ k+r+2*i≤J
    · have ht := Nat.mul_le_mul_right w valid.2
      have hk := Nat.mul_le_mul_left k (Nat.sub_le w 1)
      have hc : k*(w-1)+r*w+2*i*w≤(k+r+2*i)*w := by
        rw [add_mul,add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
      have weight : k*(w-1)+r*w+2*i*w≤W :=
        hc.trans (ht.trans (by simpa only [Nat.mul_comm] using room))
      have on : k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w≤W :=
        ⟨valid.1,valid.2,weight⟩
      simp only [ite_eq_left valid,spatialWidth,ite_eq_left on,←mul_assoc]
      constructor <;> apply Nat.mul_le_mul_right <;> omega
    · have neg : ¬(k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w≤W) :=
        fun hh => valid ⟨hh.1,hh.2.1⟩
      simp [valid,spatialWidth,neg]
  constructor <;>
    apply Finset.sum_le_sum <;> intro k _ <;>
    apply Finset.sum_le_sum <;> intro r _ <;>
    apply Finset.sum_le_sum <;> intro i _
  · exact (bounds k r i).1
  · exact (bounds k r i).2

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end UnitOfMixedTotalSlotBounds6407

-- Source unit H16TotalMomentReceipts6407.lean
section UnitOfH16TotalMomentReceipts6407
set_option Elab.async false

-- merged module TotalDegreeDiagonals6407
section Merged_TotalDegreeDiagonals6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def diagonalTop (s d : ℕ) : ℕ := min s d - (if s<d ∧ (d-s)%2=1 then 1 else 0)

theorem diagonalTop_iff {s d k : ℕ} (hs : 0<s) :
    k≤diagonalTop s d ↔ k≤d ∧ k+(d-k)%2≤s := by
  unfold diagonalTop
  by_cases h : s<d ∧ (d-s)%2=1
  · rw [if_pos h,min_eq_left (by omega : s≤d)]
    constructor
    · intro hk
      omega
    · rintro ⟨hk,hr⟩
      by_contra hn
      have e : k=s := by omega
      rw [e,h.2] at hr
      omega
  · rw [if_neg h,Nat.sub_zero]
    constructor
    · intro hk
      have hk' := le_min_iff.mp hk
      by_cases e : k=s
      · subst k
        have hz : (d-s)%2=0 := by omega
        omega
      · omega
    · rintro ⟨hk,hr⟩
      exact le_min (by omega) hk

private abbrev OldBlock (s J : ℕ) :=
  { a : Fin (s+1) × Fin 2 × Fin (J/2+1) //
    a.1.val+a.2.1.val≤s ∧ a.1.val+a.2.1.val+2*a.2.2.val≤J }

private abbrev DiagonalBlock (s J : ℕ) := Σ d : Fin (J+1), Fin (diagonalTop s d.val+1)

def diagonalEquiv (s J : ℕ) (hs : 0<s) : OldBlock s J ≃ DiagonalBlock s J where
  toFun a := by
    let k := a.val.1.val
    let r := a.val.2.1.val
    let i := a.val.2.2.val
    let d := k+r+2*i
    obtain ⟨h₁,h₂⟩ := a.property
    change k+r≤s at h₁
    change d≤J at h₂
    have hr : r<2 := a.val.2.1.isLt
    have e : (d-k)%2=r := by dsimp [d]; omega
    exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((diagonalTop_iff hs).mpr ⟨by dsimp [d]; omega,e.symm ▸ h₁⟩)⟩⟩
  invFun a := by
    let d := a.1.val
    let k := a.2.val
    let r := (d-k)%2
    let i := (d-k)/2
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ a.2.isLt)
    change k≤d ∧ k+r≤s at hh
    have hd : d≤J := a.1.isLt |> Nat.le_of_lt_succ
    have hr : r<2 := Nat.mod_lt _ (by decide)
    have e : k+r+2*i=d := by dsimp [r,i]; omega
    exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
  left_inv a := by
    obtain ⟨⟨k,r,i⟩,p⟩ := a
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Prod.ext
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)%2=r.val
        have := r.isLt
        omega
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)/2=i.val
        have := r.isLt
        omega
  right_inv a := by
    obtain ⟨d,k⟩ := a
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ k.isLt)
    have e : k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact (Fin.heq_ext_iff (congrArg (fun a => diagonalTop s a+1) e)).mpr rfl

theorem diagonal_sum (s J : ℕ) (hs : 0<s) (f : ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
      if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J then f (k.val+r.val+2*i.val) k.val else 0)=
      ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val := by
  classical
  have e := Fintype.sum_equiv (diagonalEquiv s J hs)
    (fun t : OldBlock s J => f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
    (fun t : DiagonalBlock s J => f t.1.val t.2.val)
    (fun _ => rfl)
  rw [Fintype.sum_sigma] at e
  have eq : (∑ t : OldBlock s J, f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
      ∑ t : Fin (s+1) × Fin 2 × Fin (J/2+1),
        if t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J
        then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun t : Fin (s+1) × Fin 2 × Fin (J/2+1) =>
        t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J)
      (fun t => f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
  rw [eq,Fintype.sum_prod_type] at e
  simpa only [Fintype.sum_prod_type] using e

theorem linearDimension_diagonal (w W s q T J c : ℕ) (hs : 0<s) (w' : 1≤w) (room : w*J≤W) :
    linearDimension w W s q T J c =
      ∑ d ∈ Finset.range (J+1),
        let a := diagonalTop s d
        ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d) := by
  classical
  let f (d k : ℕ) := (W-w*d+c+k)*(T+1-q*d)
  unfold linearDimension
  rw [← mixed_convert_ranges]
  calc
    _ = ∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
        if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
        then f (k.val+r.val+2*i.val) k.val else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
      · simp only [ite_eq_left h,f]
        -- The formula counts one spatial column for each two units of weight.
        have t : w*(k.val+r.val+2*i.val)≤W := (Nat.mul_le_mul_left _ h.2).trans room
        have c' : w*(k.val+r.val+2*i.val) =
            k.val*(w-1)+r.val*w+2*i.val*w+k.val := by
          have h' := Nat.mul_sub_left_distrib k.val w 1
          rw [Nat.mul_one] at h'
          have hk := Nat.mul_le_mul_left k.val w'
          rw [mul_one] at hk
          rw [mul_add,mul_add,show w*k.val=k.val*w by ring,
            show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
          omega
        exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
      · simp [h]
    _ = ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val :=
      diagonal_sum s J hs f
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun d => ∑ k : Fin (diagonalTop s d+1), f d k) (J+1)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Fin.sum_univ_eq_sum_range]
      change (∑ k ∈ Finset.range (diagonalTop s d+1),(W-w*d+c+k)*(T+1-q*d))=_
      rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,Finset.sum_range_id]
      rw [Nat.add_sub_cancel,Nat.mul_comm (diagonalTop s d+1)]
      simp only [Nat.cast_id]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_TotalDegreeDiagonals6407

-- merged module MixedTotalMoments6407
section Merged_MixedTotalMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def gradeCount (s d : ℕ) : ℕ := diagonalTop s d+1

def gradeCharge (w s d : ℕ) : ℕ :=
  w*d*gradeCount s d-(diagonalTop s d)*gradeCount s d/2

def momentsAt (w s d : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  (gradeCount s d, d*gradeCount s d,gradeCharge w s d,d*gradeCharge w s d)

def moments (w s n : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  ∑ d ∈ Finset.range n,momentsAt w s d

theorem dimension_eq_moments (w W s q T J c : ℕ) (hs : 0<s) (hw : 1≤w)
    (room : w*J≤W) (gradeRoom : q*J≤T+1) :
    let m := moments w s (J+1)
    linearDimension w W s q T J c + (W+c)*q*m.2.1+(T+1)*m.2.2.1 =
    (W+c)*(T+1)*m.1+q*m.2.2.2 := by
  rw [linearDimension_diagonal w W s q T J c hs hw room]
  have p1 : ((moments w s (J+1)).1) = ∑ d ∈ Finset.range (J+1), gradeCount s d := by
    exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : ((moments w s (J+1)).2.1) = ∑ d ∈ Finset.range (J+1), d*gradeCount s d := by
    exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : ((moments w s (J+1)).2.2.1) = ∑ d ∈ Finset.range (J+1), gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : ((moments w s (J+1)).2.2.2) = ∑ d ∈ Finset.range (J+1), d*gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  dsimp only
  rw [p1,p2,p3,p4]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have dj : d≤J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let n := gradeCount s d
  let a := diagonalTop s d
  let C := gradeCharge w s d
  have a0 : a≤d := (diagonalTop_iff hs).mp (le_refl a) |>.1
  have n0 : a*(a+1)/2≤w*d*n := by
    apply (Nat.div_le_self _ _).trans
    change a*n≤w*d*n
    exact Nat.mul_le_mul_right _ (a0.trans (Nat.le_mul_of_pos_left _ hw))
  have ch : C+a*(a+1)/2=w*d*n := Nat.sub_add_cancel n0
  have cw : W-w*d+w*d=W := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans room)
  have cg : T+1-q*d+q*d=T+1 := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans gradeRoom)
  have l : (a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n := by
    change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
    rw [add_assoc,add_comm _ C,ch,mul_comm n,←add_mul,
      add_right_comm (W-w*d) c (w*d),cw]
  change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
    (W+c)*(T+1)*n+q*(d*C)
  have fact := congrArg (fun x : ℕ => x*(T+1-q*d)) l
  rw [Nat.add_mul] at fact
  have ga := congrArg (fun x : ℕ => (W+c)*n*x) cg
  have gb := congrArg (C*·) cg
  rw [Nat.mul_add] at ga gb
  ring_nf at fact ga gb ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_MixedTotalMoments6407

-- merged module H16TotalMomentReceipts6407
section Merged_H16TotalMomentReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]

private theorem chunk_520_0 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_520_256 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel

private theorem chunk_520_512 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (512+d)) = (133216, 85195580, 89333920703856, 57894210821533086) := by decide +kernel

private theorem chunk_520_768 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (768+d)) = (133248, 119323520, 125119625372800, 112807613124033280) := by decide +kernel

private theorem chunk_520_1024 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1024+d)) = (133248, 153435008, 160888078902400, 186025594278951680) := by decide +kernel

private theorem chunk_520_1280 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1280+d)) = (133248, 187546496, 196656532432000, 277557023641025280) := by decide +kernel

private theorem chunk_520_1536 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1536+d)) = (133248, 221657984, 232424985961600, 387401901210254080) := by decide +kernel

private theorem chunk_520_1792 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1792+d)) = (133248, 255769472, 268193439491200, 515560226986638080) := by decide +kernel

private theorem chunk_520_2048 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2048+d)) = (133248, 289880960, 303961893020800, 662032000970177280) := by decide +kernel

private theorem chunk_520_2304 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2304+d)) = (133248, 323992448, 339730346550400, 826817223160871680) := by decide +kernel

private theorem chunk_520_2560 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2560+d)) = (133248, 358103936, 375498800080000, 1009915893558721280) := by decide +kernel

private theorem chunk_520_2816 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2816+d)) = (133248, 392215424, 411267253609600, 1211328012163726080) := by decide +kernel

private theorem chunk_520_3072 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3072+d)) = (133248, 426326912, 447035707139200, 1431053578975886080) := by decide +kernel

private theorem chunk_520_3328 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3328+d)) = (133248, 460438400, 482804160668800, 1669092593995201280) := by decide +kernel

private theorem chunk_520_3584 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3584+d)) = (133248, 494549888, 518572614198400, 1925445057221671680) := by decide +kernel

private theorem chunk_520_3840 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3840+d)) = (133248, 528661376, 554341067728000, 2200110968655297280) := by decide +kernel

private theorem chunk_520_4096 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4096+d)) = (133248, 562772864, 590109521257600, 2493090328296078080) := by decide +kernel

private theorem chunk_520_4352 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4352+d)) = (133248, 596884352, 625877974787200, 2804383136144014080) := by decide +kernel

private theorem chunk_520_4608 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4608+d)) = (133248, 630995840, 661646428316800, 3133989392199105280) := by decide +kernel

private theorem chunk_520_4864 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4864+d)) = (133248, 665107328, 697414881846400, 3481909096461351680) := by decide +kernel

private theorem chunk_520_5120 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5120+d)) = (133248, 699218816, 733183335376000, 3848142248930753280) := by decide +kernel

private theorem chunk_520_5376 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5376+d)) = (133248, 733330304, 768951788905600, 4232688849607310080) := by decide +kernel

private theorem chunk_520_5632 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5632+d)) = (133248, 767441792, 804720242435200, 4635548898491022080) := by decide +kernel

private theorem chunk_520_5888 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5888+d)) = (133248, 801553280, 840488695964800, 5056722395581889280) := by decide +kernel

private theorem chunk_520_6144 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6144+d)) = (133248, 835664768, 876257149494400, 5496209340879911680) := by decide +kernel

private theorem chunk_520_6400 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6400+d)) = (133248, 869776256, 912025603024000, 5954009734385089280) := by decide +kernel

private theorem chunk_520_6656 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6656+d)) = (133248, 903887744, 947794056553600, 6430123576097422080) := by decide +kernel

private theorem chunk_520_6912 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6912+d)) = (133248, 937999232, 983562510083200, 6924550866016910080) := by decide +kernel

private theorem chunk_520_7168 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7168+d)) = (133248, 972110720, 1019330963612800, 7437291604143553280) := by decide +kernel

private theorem chunk_520_7424 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7424+d)) = (133248, 1006222208, 1055099417142400, 7968345790477351680) := by decide +kernel

private theorem chunk_520_7680 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7680+d)) = (133248, 1040333696, 1090867870672000, 8517713425018305280) := by decide +kernel

private theorem chunk_520_7936 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7936+d)) = (133248, 1074445184, 1126636324201600, 9085394507766414080) := by decide +kernel

private theorem chunk_520_8192 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (8192+d)) = (133248, 1108556672, 1162404777731200, 9671389038721678080) := by decide +kernel

private theorem chunk_520_8448 : (∑ d ∈ Finset.range 153,momentsAt 1048575 520 (8448+d)) = (79637, 678825788, 711799729966240, 6067543791414081160) := by decide +kernel

private theorem prefix_520_256 : moments 1048575 520 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [moments,zero_add] using chunk_520_0

private theorem prefix_520_512 : moments 1048575 520 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 520 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_520_256,chunk_520_256]; rfl

private theorem prefix_520_768 : moments 1048575 520 768 = (264544, 129934652, 136246170756720, 75885058716806430) := by
  calc
    _ = moments 1048575 520 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_520_512,chunk_520_512]; rfl

private theorem prefix_520_1024 : moments 1048575 520 1024 = (397792, 249258172, 261365796129520, 188692671840839710) := by
  calc
    _ = moments 1048575 520 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_520_768,chunk_520_768]; rfl

private theorem prefix_520_1280 : moments 1048575 520 1280 = (531040, 402693180, 422253875031920, 374718266119791390) := by
  calc
    _ = moments 1048575 520 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_520_1024,chunk_520_1024]; rfl

private theorem prefix_520_1536 : moments 1048575 520 1536 = (664288, 590239676, 618910407463920, 652275289760816670) := by
  calc
    _ = moments 1048575 520 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_520_1280,chunk_520_1280]; rfl

private theorem prefix_520_1792 : moments 1048575 520 1792 = (797536, 811897660, 851335393425520, 1039677190971070750) := by
  calc
    _ = moments 1048575 520 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_520_1536,chunk_520_1536]; rfl

private theorem prefix_520_2048 : moments 1048575 520 2048 = (930784, 1067667132, 1119528832916720, 1555237417957708830) := by
  calc
    _ = moments 1048575 520 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_520_1792,chunk_520_1792]; rfl

private theorem prefix_520_2304 : moments 1048575 520 2304 = (1064032, 1357548092, 1423490725937520, 2217269418927886110) := by
  calc
    _ = moments 1048575 520 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_520_2048,chunk_520_2048]; rfl

private theorem prefix_520_2560 : moments 1048575 520 2560 = (1197280, 1681540540, 1763221072487920, 3044086642088757790) := by
  calc
    _ = moments 1048575 520 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_520_2304,chunk_520_2304]; rfl

private theorem prefix_520_2816 : moments 1048575 520 2816 = (1330528, 2039644476, 2138719872567920, 4054002535647479070) := by
  calc
    _ = moments 1048575 520 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_520_2560,chunk_520_2560]; rfl

private theorem prefix_520_3072 : moments 1048575 520 3072 = (1463776, 2431859900, 2549987126177520, 5265330547811205150) := by
  calc
    _ = moments 1048575 520 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_520_2816,chunk_520_2816]; rfl

private theorem prefix_520_3328 : moments 1048575 520 3328 = (1597024, 2858186812, 2997022833316720, 6696384126787091230) := by
  calc
    _ = moments 1048575 520 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_520_3072,chunk_520_3072]; rfl

private theorem prefix_520_3584 : moments 1048575 520 3584 = (1730272, 3318625212, 3479826993985520, 8365476720782292510) := by
  calc
    _ = moments 1048575 520 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_520_3328,chunk_520_3328]; rfl

private theorem prefix_520_3840 : moments 1048575 520 3840 = (1863520, 3813175100, 3998399608183920, 10290921778003964190) := by
  calc
    _ = moments 1048575 520 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_520_3584,chunk_520_3584]; rfl

private theorem prefix_520_4096 : moments 1048575 520 4096 = (1996768, 4341836476, 4552740675911920, 12491032746659261470) := by
  calc
    _ = moments 1048575 520 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_520_3840,chunk_520_3840]; rfl

private theorem prefix_520_4352 : moments 1048575 520 4352 = (2130016, 4904609340, 5142850197169520, 14984123074955339550) := by
  calc
    _ = moments 1048575 520 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_520_4096,chunk_520_4096]; rfl

private theorem prefix_520_4608 : moments 1048575 520 4608 = (2263264, 5501493692, 5768728171956720, 17788506211099353630) := by
  calc
    _ = moments 1048575 520 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_520_4352,chunk_520_4352]; rfl

private theorem prefix_520_4864 : moments 1048575 520 4864 = (2396512, 6132489532, 6430374600273520, 20922495603298458910) := by
  calc
    _ = moments 1048575 520 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_520_4608,chunk_520_4608]; rfl

private theorem prefix_520_5120 : moments 1048575 520 5120 = (2529760, 6797596860, 7127789482119920, 24404404699759810590) := by
  calc
    _ = moments 1048575 520 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_520_4864,chunk_520_4864]; rfl

private theorem prefix_520_5376 : moments 1048575 520 5376 = (2663008, 7496815676, 7860972817495920, 28252546948690563870) := by
  calc
    _ = moments 1048575 520 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_520_5120,chunk_520_5120]; rfl

private theorem prefix_520_5632 : moments 1048575 520 5632 = (2796256, 8230145980, 8629924606401520, 32485235798297873950) := by
  calc
    _ = moments 1048575 520 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_520_5376,chunk_520_5376]; rfl

private theorem prefix_520_5888 : moments 1048575 520 5888 = (2929504, 8997587772, 9434644848836720, 37120784696788896030) := by
  calc
    _ = moments 1048575 520 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_520_5632,chunk_520_5632]; rfl

private theorem prefix_520_6144 : moments 1048575 520 6144 = (3062752, 9799141052, 10275133544801520, 42177507092370785310) := by
  calc
    _ = moments 1048575 520 5888 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_520_5888,chunk_520_5888]; rfl

private theorem prefix_520_6400 : moments 1048575 520 6400 = (3196000, 10634805820, 11151390694295920, 47673716433250696990) := by
  calc
    _ = moments 1048575 520 6144 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_520_6144,chunk_520_6144]; rfl

private theorem prefix_520_6656 : moments 1048575 520 6656 = (3329248, 11504582076, 12063416297319920, 53627726167635786270) := by
  calc
    _ = moments 1048575 520 6400 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_520_6400,chunk_520_6400]; rfl

private theorem prefix_520_6912 : moments 1048575 520 6912 = (3462496, 12408469820, 13011210353873520, 60057849743733208350) := by
  calc
    _ = moments 1048575 520 6656 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_520_6656,chunk_520_6656]; rfl

private theorem prefix_520_7168 : moments 1048575 520 7168 = (3595744, 13346469052, 13994772863956720, 66982400609750118430) := by
  calc
    _ = moments 1048575 520 6912 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_520_6912,chunk_520_6912]; rfl

private theorem prefix_520_7424 : moments 1048575 520 7424 = (3728992, 14318579772, 15014103827569520, 74419692213893671710) := by
  calc
    _ = moments 1048575 520 7168 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_520_7168,chunk_520_7168]; rfl

private theorem prefix_520_7680 : moments 1048575 520 7680 = (3862240, 15324801980, 16069203244711920, 82388038004371023390) := by
  calc
    _ = moments 1048575 520 7424 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_520_7424,chunk_520_7424]; rfl

private theorem prefix_520_7936 : moments 1048575 520 7936 = (3995488, 16365135676, 17160071115383920, 90905751429389328670) := by
  calc
    _ = moments 1048575 520 7680 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_520_7680,chunk_520_7680]; rfl

private theorem prefix_520_8192 : moments 1048575 520 8192 = (4128736, 17439580860, 18286707439585520, 99991145937155742750) := by
  calc
    _ = moments 1048575 520 7936 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_520_7936,chunk_520_7936]; rfl

private theorem prefix_520_8448 : moments 1048575 520 8448 = (4261984, 18548137532, 19449112217316720, 109662534975877420830) := by
  calc
    _ = moments 1048575 520 8192 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_520_8192,chunk_520_8192]; rfl

theorem source_moments : moments 1048575 520 8601 = (4341621, 19226963320, 20160911947282960, 115730078767291501990) := by
  calc
    _ = moments 1048575 520 8448 + ∑ d ∈ Finset.range 153,momentsAt 1048575 520 (8448+d) := moments_add _ _ 8448 153
    _ = _ := by rw [prefix_520_8448,chunk_520_8448]; rfl

private theorem chunk_519_0 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_519_256 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel

private theorem chunk_519_512 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (512+d)) = (132968, 85036116, 89166710868892, 57785362158826234) := by decide +kernel

private theorem chunk_519_768 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (768+d)) = (132992, 119094400, 124879376001792, 112591124012353920) := by decide +kernel

private theorem chunk_519_1024 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1024+d)) = (132992, 153140352, 160579110120192, 185668505286003072) := by decide +kernel

private theorem chunk_519_1280 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1280+d)) = (132992, 187186304, 196278844238592, 277024150428273024) := by decide +kernel

private theorem chunk_519_1536 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1536+d)) = (132992, 221232256, 231978578356992, 386658059439163776) := by decide +kernel

private theorem chunk_519_1792 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1792+d)) = (132992, 255278208, 267678312475392, 514570232318675328) := by decide +kernel

private theorem chunk_519_2048 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2048+d)) = (132992, 289324160, 303378046593792, 660760669066807680) := by decide +kernel

private theorem chunk_519_2304 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2304+d)) = (132992, 323370112, 339077780712192, 825229369683560832) := by decide +kernel

private theorem chunk_519_2560 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2560+d)) = (132992, 357416064, 374777514830592, 1007976334168934784) := by decide +kernel

private theorem chunk_519_2816 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2816+d)) = (132992, 391462016, 410477248948992, 1209001562522929536) := by decide +kernel

private theorem chunk_519_3072 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3072+d)) = (132992, 425507968, 446176983067392, 1428305054745545088) := by decide +kernel

private theorem chunk_519_3328 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3328+d)) = (132992, 459553920, 481876717185792, 1665886810836781440) := by decide +kernel

private theorem chunk_519_3584 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3584+d)) = (132992, 493599872, 517576451304192, 1921746830796638592) := by decide +kernel

private theorem chunk_519_3840 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3840+d)) = (132992, 527645824, 553276185422592, 2195885114625116544) := by decide +kernel

private theorem chunk_519_4096 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4096+d)) = (132992, 561691776, 588975919540992, 2488301662322215296) := by decide +kernel

private theorem chunk_519_4352 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4352+d)) = (132992, 595737728, 624675653659392, 2798996473887934848) := by decide +kernel

private theorem chunk_519_4608 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4608+d)) = (132992, 629783680, 660375387777792, 3127969549322275200) := by decide +kernel

private theorem chunk_519_4864 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4864+d)) = (132992, 663829632, 696075121896192, 3475220888625236352) := by decide +kernel

private theorem chunk_519_5120 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5120+d)) = (132992, 697875584, 731774856014592, 3840750491796818304) := by decide +kernel

private theorem chunk_519_5376 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5376+d)) = (132992, 731921536, 767474590132992, 4224558358837021056) := by decide +kernel

private theorem chunk_519_5632 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5632+d)) = (132992, 765967488, 803174324251392, 4626644489745844608) := by decide +kernel

private theorem chunk_519_5888 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5888+d)) = (132992, 800013440, 838874058369792, 5047008884523288960) := by decide +kernel

private theorem chunk_519_6144 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6144+d)) = (132992, 834059392, 874573792488192, 5485651543169354112) := by decide +kernel

private theorem chunk_519_6400 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6400+d)) = (132992, 868105344, 910273526606592, 5942572465684040064) := by decide +kernel

private theorem chunk_519_6656 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6656+d)) = (132992, 902151296, 945973260724992, 6417771652067346816) := by decide +kernel

private theorem chunk_519_6912 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6912+d)) = (132992, 936197248, 981672994843392, 6911249102319274368) := by decide +kernel

private theorem chunk_519_7168 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7168+d)) = (132992, 970243200, 1017372728961792, 7423004816439822720) := by decide +kernel

private theorem chunk_519_7424 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7424+d)) = (132992, 1004289152, 1053072463080192, 7953038794428991872) := by decide +kernel

private theorem chunk_519_7680 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7680+d)) = (132992, 1038335104, 1088772197198592, 8501351036286781824) := by decide +kernel

private theorem chunk_519_7936 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7936+d)) = (132992, 1072381056, 1124471931316992, 9067941542013192576) := by decide +kernel

private theorem chunk_519_8192 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (8192+d)) = (132992, 1106427008, 1160171665435392, 9652810311608224128) := by decide +kernel

private theorem chunk_519_8448 : (∑ d ∈ Finset.range 148,momentsAt 1048575 519 (8448+d)) = (76886, 655184086, 687009633044736, 5854500071602708146) := by decide +kernel

private theorem prefix_519_256 : moments 1048575 519 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [moments,zero_add] using chunk_519_0

private theorem prefix_519_512 : moments 1048575 519 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 519 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_519_256,chunk_519_256]; rfl

private theorem prefix_519_768 : moments 1048575 519 768 = (264296, 129775188, 136078960921756, 75776210054099578) := by
  calc
    _ = moments 1048575 519 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_519_512,chunk_519_512]; rfl

private theorem prefix_519_1024 : moments 1048575 519 1024 = (397288, 248869588, 260958336923548, 188367334066453498) := by
  calc
    _ = moments 1048575 519 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_519_768,chunk_519_768]; rfl

private theorem prefix_519_1280 : moments 1048575 519 1280 = (530280, 402009940, 421537447043740, 374035839352456570) := by
  calc
    _ = moments 1048575 519 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_519_1024,chunk_519_1024]; rfl

private theorem prefix_519_1536 : moments 1048575 519 1536 = (663272, 589196244, 617816291282332, 651059989780729594) := by
  calc
    _ = moments 1048575 519 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_519_1280,chunk_519_1280]; rfl

private theorem prefix_519_1792 : moments 1048575 519 1792 = (796264, 810428500, 849794869639324, 1037718049219893370) := by
  calc
    _ = moments 1048575 519 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_519_1536,chunk_519_1536]; rfl

private theorem prefix_519_2048 : moments 1048575 519 2048 = (929256, 1065706708, 1117473182114716, 1552288281538568698) := by
  calc
    _ = moments 1048575 519 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_519_1792,chunk_519_1792]; rfl

private theorem prefix_519_2304 : moments 1048575 519 2304 = (1062248, 1355030868, 1420851228708508, 2213048950605376378) := by
  calc
    _ = moments 1048575 519 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_519_2048,chunk_519_2048]; rfl

private theorem prefix_519_2560 : moments 1048575 519 2560 = (1195240, 1678400980, 1759929009420700, 3038278320288937210) := by
  calc
    _ = moments 1048575 519 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_519_2304,chunk_519_2304]; rfl

private theorem prefix_519_2816 : moments 1048575 519 2816 = (1328232, 2035817044, 2134706524251292, 4046254654457871994) := by
  calc
    _ = moments 1048575 519 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_519_2560,chunk_519_2560]; rfl

private theorem prefix_519_3072 : moments 1048575 519 3072 = (1461224, 2427279060, 2545183773200284, 5255256216980801530) := by
  calc
    _ = moments 1048575 519 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_519_2816,chunk_519_2816]; rfl

private theorem prefix_519_3328 : moments 1048575 519 3328 = (1594216, 2852787028, 2991360756267676, 6683561271726346618) := by
  calc
    _ = moments 1048575 519 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_519_3072,chunk_519_3072]; rfl

private theorem prefix_519_3584 : moments 1048575 519 3584 = (1727208, 3312340948, 3473237473453468, 8349448082563128058) := by
  calc
    _ = moments 1048575 519 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_519_3328,chunk_519_3328]; rfl

private theorem prefix_519_3840 : moments 1048575 519 3840 = (1860200, 3805940820, 3990813924757660, 10271194913359766650) := by
  calc
    _ = moments 1048575 519 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_519_3584,chunk_519_3584]; rfl

private theorem prefix_519_4096 : moments 1048575 519 4096 = (1993192, 4333586644, 4544090110180252, 12467080027984883194) := by
  calc
    _ = moments 1048575 519 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_519_3840,chunk_519_3840]; rfl

private theorem prefix_519_4352 : moments 1048575 519 4352 = (2126184, 4895278420, 5133066029721244, 14955381690307098490) := by
  calc
    _ = moments 1048575 519 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_519_4096,chunk_519_4096]; rfl

private theorem prefix_519_4608 : moments 1048575 519 4608 = (2259176, 5491016148, 5757741683380636, 17754378164195033338) := by
  calc
    _ = moments 1048575 519 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_519_4352,chunk_519_4352]; rfl

private theorem prefix_519_4864 : moments 1048575 519 4864 = (2392168, 6120799828, 6418117071158428, 20882347713517308538) := by
  calc
    _ = moments 1048575 519 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_519_4608,chunk_519_4608]; rfl

private theorem prefix_519_5120 : moments 1048575 519 5120 = (2525160, 6784629460, 7114192193054620, 24357568602142544890) := by
  calc
    _ = moments 1048575 519 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_519_4864,chunk_519_4864]; rfl

private theorem prefix_519_5376 : moments 1048575 519 5376 = (2658152, 7482505044, 7845967049069212, 28198319093939363194) := by
  calc
    _ = moments 1048575 519 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_519_5120,chunk_519_5120]; rfl

private theorem prefix_519_5632 : moments 1048575 519 5632 = (2791144, 8214426580, 8613441639202204, 32422877452776384250) := by
  calc
    _ = moments 1048575 519 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_519_5376,chunk_519_5376]; rfl

private theorem prefix_519_5888 : moments 1048575 519 5888 = (2924136, 8980394068, 9416615963453596, 37049521942522228858) := by
  calc
    _ = moments 1048575 519 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_519_5632,chunk_519_5632]; rfl

private theorem prefix_519_6144 : moments 1048575 519 6144 = (3057128, 9780407508, 10255490021823388, 42096530827045517818) := by
  calc
    _ = moments 1048575 519 5888 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_519_5888,chunk_519_5888]; rfl

private theorem prefix_519_6400 : moments 1048575 519 6400 = (3190120, 10614466900, 11130063814311580, 47582182370214871930) := by
  calc
    _ = moments 1048575 519 6144 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_519_6144,chunk_519_6144]; rfl

private theorem prefix_519_6656 : moments 1048575 519 6656 = (3323112, 11482572244, 12040337340918172, 53524754835898911994) := by
  calc
    _ = moments 1048575 519 6400 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_519_6400,chunk_519_6400]; rfl

private theorem prefix_519_6912 : moments 1048575 519 6912 = (3456104, 12384723540, 12986310601643164, 59942526487966258810) := by
  calc
    _ = moments 1048575 519 6656 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_519_6656,chunk_519_6656]; rfl

private theorem prefix_519_7168 : moments 1048575 519 7168 = (3589096, 13320920788, 13967983596486556, 66853775590285533178) := by
  calc
    _ = moments 1048575 519 6912 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_519_6912,chunk_519_6912]; rfl

private theorem prefix_519_7424 : moments 1048575 519 7424 = (3722088, 14291163988, 14985356325448348, 74276780406725355898) := by
  calc
    _ = moments 1048575 519 7168 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_519_7168,chunk_519_7168]; rfl

private theorem prefix_519_7680 : moments 1048575 519 7680 = (3855080, 15295453140, 16038428788528540, 82229819201154347770) := by
  calc
    _ = moments 1048575 519 7424 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_519_7424,chunk_519_7424]; rfl

private theorem prefix_519_7936 : moments 1048575 519 7936 = (3988072, 16333788244, 17127200985727132, 90731170237441129594) := by
  calc
    _ = moments 1048575 519 7680 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_519_7680,chunk_519_7680]; rfl

private theorem prefix_519_8192 : moments 1048575 519 8192 = (4121064, 17406169300, 18251672917044124, 99799111779454322170) := by
  calc
    _ = moments 1048575 519 7936 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_519_7936,chunk_519_7936]; rfl

private theorem prefix_519_8448 : moments 1048575 519 8448 = (4254056, 18512596308, 19411844582479516, 109451922091062546298) := by
  calc
    _ = moments 1048575 519 8192 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_519_8192,chunk_519_8192]; rfl

theorem cofactor_moments : moments 1048575 519 8596 = (4330942, 19167780394, 20098854215524252, 115306422162665254444) := by
  calc
    _ = moments 1048575 519 8448 + ∑ d ∈ Finset.range 148,momentsAt 1048575 519 (8448+d) := moments_add _ _ 8448 148
    _ = _ := by rw [prefix_519_8448,chunk_519_8448]; rfl

end ProximityPrize.SubmissionBinaryLower.B6407H16Moments

end Merged_H16TotalMomentReceipts6407
end UnitOfH16TotalMomentReceipts6407

-- Source unit HomogeneousShearFast6407.lean
section UnitOfHomogeneousShearFast6407
set_option Elab.async false

-- merged module HomogeneousShearSlots6407
section Merged_HomogeneousShearSlots6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open B6401QuotInterp
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def flatCharge (w t J : ℕ) (e : ℕ×ℕ×ℕ×ℕ) : ℕ :=
  e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*cut J (grade e)

abbrev FlatSlots (w W s J t : ℕ) :=
  {e : KerDIdx w W s // 2*e.val.2.2.1+e.val.2.1≤J ∧ flatCharge w t J e.val≤W}

private theorem flatten_charge (w t J d k r i x : ℕ)
    (gd : k+(2*i+r)=d-cut J d) :
    flatCharge w t J (k+cut J d,r,i,x) =
      k*(w-1)+r*w+2*i*w+2*x+tax w t J d := by
  have dt : k+cut J d+(2*i+r)=d := by unfold cut at *; omega
  simp only [flatCharge,grade,dt,tax]
  ring

private theorem sigma_raw_ext {w W s J t : ℕ} {x y : ShearSlots w W s J t}
    (d : x.1.val=y.1.val) (e : x.2.val.val=y.2.val.val) : x=y := by
  obtain ⟨u,x⟩ := x
  obtain ⟨v,y⟩ := y
  have eq : u=v := Fin.ext d
  subst v
  exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))

noncomputable def flatSlotsEquiv (w W s J t : ℕ) (hw : 1<w) :
    ShearSlots w W s J t ≃ FlatSlots w W s J t where
  toFun z := by
    obtain ⟨d,e⟩ := z
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩ := e
    obtain ⟨gd,tw,ss⟩ := h
    change k+(2*i+r)=d.val-cut J d.val at gd
    have ord : 2*i+r≤J := by unfold cut at *; omega
    obtain ⟨rr,ks,kw⟩ := (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
    have affine := flatten_charge w t J d.val k r i x gd
    have weight : flatCharge w t J (k+cut J d.val,r,i,x)≤W := by omega
    refine ⟨⟨(k+cut J d.val,r,i,x),?_⟩,ord,weight⟩
    apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
    refine ⟨rr,by omega,?_⟩
    simpa only [flatCharge] using (show (k+cut J d.val)*(w-1)+r*w+2*i*w+2*x≤W by
      have expanded := weight
      unfold flatCharge at expanded
      dsimp only at expanded
      omega)
  invFun z := by
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩ := z
    change flatCharge w t J (k,r,i,x)≤W at weight
    let d := k+(2*i+r)
    let ell := cut J d
    change 2*i+r≤J at ord
    have ek : ell≤k := by unfold ell cut d; omega
    have dd : k-ell+(2*i+r)=d-cut J d := by
      change _=d-ell
      omega
    obtain ⟨rr,ks,kw⟩ := (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
    have dw : d≤W := by
      have hk := Nat.mul_le_mul_left k (show 1≤w-1 by omega)
      have hr := Nat.mul_le_mul_left r (show 1≤w by omega)
      have hi := Nat.mul_le_mul_left (2*i) (show 1≤w by omega)
      simp only [Nat.mul_one] at *
      change k+(2*i+r)≤W
      omega
    have affine := flatten_charge w t J d (k-ell) r i x dd
    have ex : k-ell+cut J d=k := Nat.sub_add_cancel ek
    rw [ex] at affine
    have tw : tax w t J d≤W := by omega
    have ss : cut J d≤s := ek.trans (by omega)
    have mm : (k-ell,r,i,x)∈kerDIdxFinset w (W-tax w t J d) (s-cut J d) := by
      apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
      refine ⟨rr,?_,?_⟩
      · change k-ell+r≤s-ell
        omega
      · omega
    exact ⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
  left_inv z := by
    obtain ⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩ := z
    have e : k+cut J d+(2*i+r)=d := by
      change k+(2*i+r)=d-cut J d at gd
      unfold cut at *
      omega
    apply sigma_raw_ext
    · exact e
    · change (k+cut J d-cut J (k+cut J d+(2*i+r)),r,i,x)=(k,r,i,x)
      rw [e,Nat.add_sub_cancel]
  right_inv z := by
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩ := z
    apply Subtype.ext
    apply Subtype.ext
    change (k-cut J (k+(2*i+r))+cut J (k+(2*i+r)),r,i,x)=(k,r,i,x)
    have ek : cut J (k+(2*i+r))≤k := by
      change 2*i+r≤J at ord
      unfold cut
      omega
    rw [Nat.sub_add_cancel ek]

theorem flatSlots_card (w W s J t : ℕ) (hw : 1<w) :
    Fintype.card (ShearSlots w W s J t)=Fintype.card (FlatSlots w W s J t) :=
  Fintype.card_congr (flatSlotsEquiv w W s J t hw)

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearSlots6407

-- merged module HomogeneousShearCount6407
section Merged_HomogeneousShearCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def flatWidth (w W s J t k r i : ℕ) : ℕ :=
  if k+r≤s ∧ 2*i+r≤J ∧ flatCharge w t J (k,r,i,0)≤W then
    (W-flatCharge w t J (k,r,i,0))/2+1
  else 0

theorem flatWidth_iff (w W s J t k r i x : ℕ) :
    x<flatWidth w W s J t k r i ↔
      k+r≤s ∧ 2*i+r≤J ∧ flatCharge w t J (k,r,i,x)≤W := by
  have e : flatCharge w t J (k,r,i,x)=flatCharge w t J (k,r,i,0)+2*x := by
    simp [flatCharge,grade]
    omega
  rw [e]
  unfold flatWidth
  split_ifs with h
  · obtain ⟨hs,hj,hw⟩ := h
    simp only [hs,hj,true_and]
    omega
  · constructor
    · intro hx
      omega
    · rintro ⟨hs,hj,hw⟩
      exact (h ⟨hs,hj,by omega⟩).elim

abbrev NestedSlots (w W s J t : ℕ) :=
  Σ k : Fin (s+1),Σ r : Fin 2,Σ i : Fin (J/2+1),
    Fin (flatWidth w W s J t k.val r.val i.val)

noncomputable def flatToNested (w W s J t : ℕ) (hw : 1<w) :
    FlatSlots w W s J t ≃ NestedSlots w W s J t where
  toFun e := by
    obtain ⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩ := e
    change 2*i+r≤J at hj
    obtain ⟨rr,kr,_⟩ := (mem_kerDIdxFinset_iff w W s (by omega) k r i x).mp p
    exact ⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
      ⟨x,(flatWidth_iff w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
  invFun e := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩ := e
    have h : x<flatWidth w W s J t k r i := hx
    obtain ⟨kr,hj,hw'⟩ := (flatWidth_iff w W s J t k r i x).mp h
    have base : k*(w-1)+r*w+2*i*w+2*x≤W := by
      unfold flatCharge at hw'
      dsimp only at hw'
      omega
    exact ⟨⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s (by omega) k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
  left_inv := by
    rintro ⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
    rfl

def shearCount (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    flatWidth w W s J t k r i

theorem shearCount_card (w W s J t : ℕ) (hw : 1<w) :
    Fintype.card (ShearSlots w W s J t)=shearCount w W s J t := by
  rw [flatSlots_card w W s J t hw,Fintype.card_congr (flatToNested w W s J t hw)]
  simp only [NestedSlots,Fintype.card_sigma,Fintype.card_fin,shearCount]
  have inner (k r : ℕ) : (∑ i : Fin (J/2+1),flatWidth w W s J t k r i.val)=
      ∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => flatWidth w W s J t k r i) (J/2+1)
  have mid (k : ℕ) : (∑ r : Fin 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r.val i)=
      ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i :=
    Fin.sum_univ_eq_sum_range (fun r : ℕ =>
      ∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i) (s+1)

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCount6407

-- merged module HomogeneousShearMonotone6407
section Merged_HomogeneousShearMonotone6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

def evenCount (z : ℤ) : ℤ := max 0 (z/2+1)

private theorem evenCount_pair_step (u v L : ℤ) (h : v<u) (L0 : 0≤L) :
    evenCount (u-L-1)+evenCount v≤evenCount u+evenCount (v-L) := by
  unfold evenCount
  simp only [max_def]
  split <;> split <;> split <;> split <;> omega


theorem flatWidth_anti (w W s J k r i : ℕ) {t t' : ℕ} (le : t≤t') :
    flatWidth w W s J t' k r i≤flatWidth w W s J t k r i := by
  have m := Nat.mul_le_mul_right (cut J (grade (k,r,i,0))) le
  have hh : flatCharge w t J (k,r,i,0)≤flatCharge w t' J (k,r,i,0) := by
    unfold flatCharge
    exact Nat.add_le_add_left m _
  unfold flatWidth
  split_ifs <;> omega

private theorem width_evenCount (w W s J t k r i : ℕ)
    (ks : k+r≤s) (js : 2*i+r≤J) :
    ((flatWidth w W s J t k r i : ℕ):ℤ)=
      evenCount ((W:ℤ)-flatCharge w t J (k,r,i,0)) := by
  simp only [flatWidth,ks,js,true_and,evenCount]
  by_cases h : flatCharge w t J (k,r,i,0)≤W
  · rw [if_pos h]
    simp only [Nat.cast_add,Nat.cast_one,Int.natCast_ediv,Nat.cast_ofNat,Int.ofNat_sub h]
    omega
  · rw [if_neg h,Nat.cast_zero]
    omega

theorem flatWidth_pair_step (w W WF s J t k r i : ℕ)
    (hw : 1≤w) (hW : WF≤W) (hs : 1≤s) (hJ : 4≤J) (bound : t+5*w≤WF) :
    flatWidth w W s J (t+1) (k+1) r (i+2)+flatWidth w (W-WF) (s-1) (J-4) t k r i≤
      flatWidth w W s J t (k+1) r (i+2)+flatWidth w (W-WF) (s-1) (J-4) (t+1) k r i := by
  by_cases valid : k+r≤s-1 ∧ 2*i+r≤J-4
  · have ks : k+1+r≤s := by omega
    have js : 2*(i+2)+r≤J := by omega
    rw [←Int.ofNat_le]
    simp only [Nat.cast_add,width_evenCount _ _ _ _ _ _ _ _ ks js,
      width_evenCount _ _ _ _ _ _ _ _ valid.1 valid.2]
    let C := k*(w-1)+r*w+2*i*w
    let d := grade (k,r,i,0)
    let ell := cut (J-4) d
    let ell' := cut J (grade (k+1,r,i+2,0))
    have dadd : grade (k+1,r,i+2,0)=d+5 := by unfold d grade; dsimp only; omega
    have affC (q : ℕ) : flatCharge w q (J-4) (k,r,i,0)=C+q*ell := by
      simp [C,ell,d,flatCharge]
    have affS (q : ℕ) : flatCharge w q J (k+1,r,i+2,0)=C+(5*w-1)+q*ell' := by
      have e : 5*w-1=(w-1)+4*w := by omega
      simp [C,ell',flatCharge,e]
      ring
    rw [affC,affC,affS,affS]
    have eq : (ell=0 ∧ ell'=0) ∨ ell'=ell+1 := by
      unfold ell ell'
      rw [dadd]
      unfold cut
      omega
    rcases eq with ⟨a,b⟩|b
    · simp [a,b]
    · let U := (W:ℤ)-(C+(5*w-1)+t*ell':ℕ)
      let V := ((W-WF:ℕ):ℤ)-(C+t*ell:ℕ)
      have uv : V<U := by
        dsimp only [U,V]
        rw [Int.ofNat_sub hW,b]
        push_cast
        have hprod : (t:ℤ)*(ell+1)=(t:ℤ)*ell+t := by ring
        rw [hprod]
        have sub : ((5*w-1:ℕ):ℤ)=5*(w:ℤ)-1 := by omega
        omega
      have e₁ : (W:ℤ)-(C+(5*w-1)+(t+1)*ell':ℕ)=U-ell-1 := by
        simp only [U,Nat.cast_add,Nat.cast_mul,Nat.cast_one,b]
        push_cast
        ring
      have e₂ : ((W-WF:ℕ):ℤ)-(C+(t+1)*ell:ℕ)=V-ell := by
        simp only [V,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
        ring
      rw [e₁,e₂]
      exact evenCount_pair_step U V ell uv (by omega)
  · have invalid : ¬(k+1+r≤s ∧ 2*(i+2)+r≤J) := by
      intro h
      exact valid ⟨by omega,by omega⟩
    have z (q : ℕ) : flatWidth w (W-WF) (s-1) (J-4) q k r i=0 := by
      unfold flatWidth
      exact if_neg (fun h => valid ⟨h.1,h.2.1⟩)
    have z' (q : ℕ) : flatWidth w W s J q (k+1) r (i+2)=0 := by
      unfold flatWidth
      exact if_neg (fun h => invalid ⟨h.1,h.2.1⟩)
    simp [z,z']


private def earlySlope (w W s J t : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t 0 r i

private def earlyOrdinate (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range 2,
    flatWidth w W s J t (k+1) r i

private def pairedSource (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),
    flatWidth w W s J t (k+1) r (i+2)

private theorem source_partition (w W s J t : ℕ) (hJ : 4≤J) :
    shearCount w W s J t=earlySlope w W s J t+earlyOrdinate w W s J t+pairedSource w W s J t := by
  let f (k r i : ℕ) := flatWidth w W s J t k r i
  have first :
      (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=
      earlySlope w W s J t+∑ k∈Finset.range s,∑ r∈Finset.range 2,
        ∑ i∈Finset.range (J/2+1),f (k+1) r i := by
    rw [show s+1=1+s by omega,Finset.sum_range_add]
    simp [earlySlope,f,Nat.add_comm]
  have third (k r : ℕ) :
      (∑ i∈Finset.range (J/2+1),f (k+1) r i)=
        (∑ i∈Finset.range 2,f (k+1) r i)+
          ∑ i∈Finset.range ((J-4)/2+1),f (k+1) r (i+2) := by
    rw [show J/2+1=2+((J-4)/2+1) by omega,Finset.sum_range_add]
    simp only [Nat.add_comm 2]
  change (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=_
  rw [first]
  simp_rw [third,Finset.sum_add_distrib]
  simp only [earlyOrdinate,pairedSource,f,add_assoc]

/-- A source/cofactor pair loses its volume margin monotonically while the
unrounded paired source-width excess is positive. -/
theorem shearCount_pair_step (w W WF s J t : ℕ)
    (hw : 1≤w) (hW : WF≤W) (hs : 1≤s) (hJ : 4≤J) (bound : t+5*w≤WF) :
    shearCount w W s J (t+1)+shearCount w (W-WF) (s-1) (J-4) t≤
      shearCount w W s J t+shearCount w (W-WF) (s-1) (J-4) (t+1) := by
  have a : earlySlope w W s J (t+1)≤earlySlope w W s J t := by
    exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_anti _ _ _ _ _ _ _ (by omega)))
  have b : earlyOrdinate w W s J (t+1)≤earlyOrdinate w W s J t := by
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_anti _ _ _ _ _ _ _ (by omega))))
  have pair :
      pairedSource w W s J (t+1)+shearCount w (W-WF) (s-1) (J-4) t≤
        pairedSource w W s J t+shearCount w (W-WF) (s-1) (J-4) (t+1) := by
    unfold pairedSource shearCount
    rw [show s-1+1=s by omega]
    simp_rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_pair_step w W WF s J t k r i hw hW hs hJ bound)))
  rw [source_partition _ _ _ _ _ hJ,source_partition _ _ _ _ _ hJ]
  omega

theorem shearCount_pair_anti (w W WF s J lo hi : ℕ) (hl : lo≤hi)
    (hw : 1≤w) (hW : WF≤W) (hs : 1≤s) (hJ : 4≤J) (bound : hi+5*w≤WF+1) :
    shearCount w W s J hi+shearCount w (W-WF) (s-1) (J-4) lo≤
      shearCount w W s J lo+shearCount w (W-WF) (s-1) (J-4) hi := by
  induction hi, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ hi hle ih =>
    have step := shearCount_pair_step w W WF s J hi hw hW hs hJ (by omega)
    have prev := ih (by omega)
    omega

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearMonotone6407

-- merged module HomogeneousShearFast6407
section Merged_HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem block_sum (w r t : ℕ) (h : t≤r/(2*w)) :
    (∑ b∈Finset.range (t+1),((r-2*b*w)/2+1))=(t+1)*(r/2+1)-w*t*(t+1)/2 := by
  let c := r/2+1
  have lo (b : ℕ) (hb : b∈Finset.range (t+1)) : 2*(b*w)≤r := by
    have le := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans h
    have h₁ := Nat.mul_le_mul_right (2*w) le
    have h₂ := Nat.div_mul_le_self r (2*w)
    have e : b*(2*w)=2*(b*w) := by ring
    rw [e] at h₁
    exact h₁.trans h₂
  have term (b : ℕ) (hb : b∈Finset.range (t+1)) : (r-2*b*w)/2+1=c-b*w := by
    have le := lo b hb
    rw [show 2*b*w=2*(b*w) by ring]
    unfold c
    omega
  rw [Finset.sum_congr rfl term]
  have mass : (∑ b∈Finset.range (t+1),(c-b*w))+(∑ b∈Finset.range (t+1),b*w)=(t+1)*c := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _b∈Finset.range (t+1),c := by
        apply Finset.sum_congr rfl
        intro b hb
        have le := lo b hb
        unfold c
        omega
      _ = _ := by simp [nsmul_eq_mul]
  rw [←Finset.sum_mul,Finset.sum_range_id,Nat.add_sub_cancel] at mass
  have eq : ((t+1)*t/2)*w=w*t*(t+1)/2 := by
    have ev : 2∣(t+1)*t := by
      rw [mul_comm]
      exact even_iff_two_dvd.mp (Nat.even_mul_succ_self t)
    rw [show w*t*(t+1)=w*((t+1)*t) by ring,Nat.mul_div_assoc w ev,mul_comm w]
  rw [eq] at mass
  exact Nat.eq_sub_of_add_eq mass


def linearWidth (w rem i : ℕ) : ℕ :=
  if 2*i*w≤rem then (rem-2*i*w)/2+1 else 0

def linearCount (w rem n : ℕ) : ℕ :=
  let m := min n (rem/(2*w)+1)
  m*(rem/2+1)-w*(m-1)*m/2

theorem linearCount_eq (w rem n : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range n,linearWidth w rem i)=linearCount w rem n := by
  let m := min n (rem/(2*w)+1)
  have mn : m≤n := min_le_left _ _
  have mm : m≤rem/(2*w)+1 := min_le_right _ _
  have eq :
      (∑ i∈Finset.range n,linearWidth w rem i)=∑ i∈Finset.range m,linearWidth w rem i := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr mn)
    intro i hi ni
    have nn := Finset.mem_range.mp hi
    have not := not_lt.mp (fun h => ni (Finset.mem_range.mpr h))
    have nd : rem/(2*w) < i := by
      have h : m=rem/(2*w)+1 := by
        unfold m at not ⊢
        omega
      omega
    apply if_neg
    intro ph
    have prod : i*(2*w)≤rem := by
      calc
        _ = 2*i*w := by ring
        _ ≤ _ := ph
    have z : i≤rem/(2*w) := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mpr prod
    omega
  rw [eq]
  have rwSum :
      (∑ i∈Finset.range m,linearWidth w rem i)=∑ i∈Finset.range m,((rem-2*i*w)/2+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have le : i≤rem/(2*w) := by have := Finset.mem_range.mp hi; omega
    have pot := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp le
    unfold linearWidth
    rw [if_pos (by rwa [show 2*i*w=i*(2*w) by ring])]
  rw [rwSum]
  change (∑ i∈Finset.range m,((rem-2*i*w)/2+1))=m*(rem/2+1)-w*(m-1)*m/2
  cases hm : m with
  | zero => simp
  | succ p =>
    have le : p≤rem/(2*w) := by omega
    simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using block_sum w rem p le

def fastParityShear (w W s J t k r : ℕ) : ℕ :=
  let cost := k*(w-1)+r*w
  if k+r≤s ∧ r≤J ∧ cost≤W then
    let N := (J-r)/2+1
    let m := min N (if k+r≤J then (J-(k+r))/2+1 else 0)
    let q := cost+2*m*w+t*cut J (k+(2*m+r))
    linearCount w (W-cost) m+
      (if m<N ∧ q≤W then linearCount (w+t) (W-q) (N-m) else 0)
  else 0

private theorem truncate_ordinate (w W s J t k r : ℕ) (rj : r≤J) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i)=
      ∑ i∈Finset.range ((J-r)/2+1),flatWidth w W s J t k r i := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i _ bad
  have h : (J-r)/2+1 ≤ i := not_lt.mp (fun h => bad (Finset.mem_range.mpr h))
  unfold flatWidth
  apply if_neg
  intro h'
  omega

theorem fastParityShear_eq (w W s J t k r : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i)=fastParityShear w W s J t k r := by
  let cost := k*(w-1)+r*w
  have base (i : ℕ) : flatCharge w t J (k,r,i,0)=cost+2*i*w+t*cut J (k+(2*i+r)) := by
    simp [flatCharge,grade,cost]
  have base_le (i : ℕ) : cost≤flatCharge w t J (k,r,i,0) := by rw [base]; omega
  unfold fastParityShear
  change _=if k+r≤s ∧ r≤J ∧ cost≤W then _ else 0
  by_cases ok : k+r≤s ∧ r≤J ∧ cost≤W
  · rw [if_pos ok]
    obtain ⟨ks,rj,cw⟩ := ok
    rw [truncate_ordinate w W s J t k r rj]
    let N := (J-r)/2+1
    let m := min N (if k+r≤J then (J-(k+r))/2+1 else 0)
    let q := cost+2*m*w+t*cut J (k+(2*m+r))
    have mn : m≤N := min_le_left _ _
    change (∑ i∈Finset.range N,flatWidth w W s J t k r i)=
      linearCount w (W-cost) m+
        (if m<N ∧ q≤W then linearCount (w+t) (W-q) (N-m) else 0)
    conv_lhs => rw [show N=m+(N-m) by omega,Finset.sum_range_add]
    congr 1
    · rw [←linearCount_eq _ _ _ hw]
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      have iN := il.trans_le mn
      have j0 : 2*i+r≤J := by dsimp only [N] at iN; omega
      have gf : k+(2*i+r)≤J := by
        have h : i<(if k+r≤J then (J-(k+r))/2+1 else 0) :=
          il.trans_le (min_le_right _ _)
        split_ifs at h <;> omega
      have e : flatCharge w t J (k,r,i,0)=cost+2*i*w := by
        rw [base,cut,Nat.sub_eq_zero_of_le gf,mul_zero,add_zero]
      unfold flatWidth linearWidth
      rw [e]
      split_ifs <;> omega
    · by_cases mn' : m<N
      · have taxable : J<k+(2*m+r) := by
          have en : m=(if k+r≤J then (J-(k+r))/2+1 else 0) := by
            unfold m at mn' ⊢
            split_ifs at mn' ⊢ <;> omega
          split_ifs at en <;> omega
        have e (i : ℕ) : flatCharge w t J (k,r,m+i,0)=q+2*i*(w+t) := by
          rw [base]
          have v : cut J (k+(2*(m+i)+r))=cut J (k+(2*m+r))+2*i := by
            unfold cut
            omega
          rw [v]
          unfold q
          ring
        by_cases qw : q≤W
        · rw [if_pos ⟨mn',qw⟩,←linearCount_eq _ _ _ (by omega)]
          apply Finset.sum_congr rfl
          intro i hi
          have il := Finset.mem_range.mp hi
          have iN : m+i<N := by omega
          have j0 : 2*(m+i)+r≤J := by dsimp only [N] at iN; omega
          unfold flatWidth linearWidth
          rw [e]
          split_ifs <;> omega
        · rw [if_neg (fun h => qw h.2)]
          apply Finset.sum_eq_zero
          intro i hi
          unfold flatWidth
          rw [e]
          apply if_neg
          intro h
          omega
      · have em : N-m=0 := by omega
        rw [if_neg (fun h => mn' h.1),em]
        simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro i _
    unfold flatWidth
    apply if_neg
    intro h
    exact ok ⟨h.1,by omega,(base_le i).trans h.2.2⟩

def fastShearCount (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,fastParityShear w W s J t k r

theorem fastShearCount_eq (w W s J t : ℕ) (hw : 0<w) :
    shearCount w W s J t=fastShearCount w W s J t := by
  unfold shearCount fastShearCount
  simp_rw [fastParityShear_eq _ _ _ _ _ _ _ hw]

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearFast6407
end UnitOfHomogeneousShearFast6407

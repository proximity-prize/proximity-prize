import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

section
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
theorem general_polar_mass_high_three51 (x : F) {p q r V M J k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (line : M*J=q*V+p) (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (q0 : 0≤ ord x q) (p2s : p=0 ∨ 2≤ ord x p) (r2 : r=0 ∨ 4≤ ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 7≤2*ord x p+ord x V) ∧ (5≤2*ord x q+ord x V) ∧
      (r=0 ∨ 9≤2*ord x r+ord x V)) :
    2*max 0 (-ord x J)+2≤ ord x k := by
  have p1 : p=0 ∨ 1≤ ord x p := p2s.imp_right (by omega)
  let m := -ord x V
  have p2min : p^2=0 ∨ 4≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := p2s.resolve_left z; omega)
  have qr2min : q*r=0 ∨ 4≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := r2.resolve_left z; omega)
  have knn := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2min qr2min
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at knn
  by_cases jz : J=0
  · rw [jz,general_ord_zero,neg_zero,max_self,mul_zero]
    omega
  have close (h : V=0 ∨ 1≤ ord x V) : 0≤ ord x J := by
    have qV : q*V=0 ∨ 1≤ ord x (q*V) := by
      by_cases z : V=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x qn z]
      exact Or.inr (by have h := h.resolve_left z; omega)
    have o := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
    rw [min_self,←line,ord_mul x Mn jz,me] at o
    omega
  by_cases e : V=0 ∨ 1≤ ord x V
  · rw [max_eq_left (by have h := close e; omega),mul_zero]
    omega
  have Vn : V≠0 := fun z => e (Or.inl z)
  have v0 : ord x V≤0 := by by_contra! h; exact e (Or.inr (by omega))
  obtain ⟨pp,qq,rr⟩ := mixed Vn v0
  have vm : ord x V= -m := by simp only [m,neg_neg]
  rw [vm] at pp qq rr
  have pmin : p^2=0 ∨ m+7≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := pp.resolve_left z; omega)
  have qrmin : q*r=0 ∨ m+7≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := rr.resolve_left z; omega)
  have kk := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pmin qrmin
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at kk
  have qV : q*V=0 ∨ ord x q-m≤ ord x (q*V) := by
    rw [ord_mul x qn Vn,vm]
    exact Or.inr (by omega)
  have jj := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
  rw [←line,ord_mul x Mn jz,me] at jj
  by_cases pole : ord x J<0
  · rw [max_eq_right (by omega)]
    have g : ord x q-m≤1 := by
      by_contra! contr
      rw [min_eq_right contr.le] at jj
      omega
    rw [min_eq_left g] at jj
    omega
  · rw [max_eq_left (by omega),mul_zero]
    omega

end

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_shifted_p_order_two51 {D : KerD45Data} (i : I) (hk3 : D.k i=3)
    (bn : D.gj 1≠0) (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let r_y := p+q*C (D.y i)
    r_y=0 ∨ 2≤ r_y.rootMultiplicity x := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let r_y := p+q*y
  let c := D.f1.eval y
  have eq : r_y^2=(D.gj 2*c).derivative := (native_shifted_wronskians p q r y p2 q2 r2).1
  by_cases rn : r_y=0
  · exact Or.inl rn
  have dn : (D.gj 2*c).derivative≠0 := fun e => pow_ne_zero _ rn (eq.trans e)
  have cn : c≠0 := fun z => dn (by rw [z,mul_zero,derivative_zero])
  have cmin : 5≤ c.rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
    change 2*D.k i-1≤ c.rootMultiplicity x at h
    omega
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2*c) x dn
  rw [rootMultiplicity_mul (mul_ne_zero D.g2_ne_zero cn),←eq,pow_two,rootMultiplicity_mul (mul_ne_zero rn rn)] at d
  exact Or.inr (by change 2≤ r_y.rootMultiplicity x; omega)

theorem native_polar_tight_site51 {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) (x : L) :
    2*max 0 (-ord x (ext (nativePolarQuotient S p q)))+2*threeSiteIndicator D x≤
      ord x (ext (nativeDeterminantValue p q r))+4*squarePolarAllowance D x := by
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let R := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let J := ext (nativePolarQuotient S p q)
  let v := ext (planeValue S)
  let k := ext (nativeDeterminantValue p q r)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have Mne : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kn : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have line : M*J=Q*v+P := by
    have h : planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
  have det : M^2*k=P^2+Q*R := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=
        (planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  change 2*max 0 (-ord x J)+2*threeSiteIndicator D x≤ ord x k+4*squarePolarAllowance D x
  by_cases hh : x∈threePolarNodes D
  · have one : threeSiteIndicator D x=1 := by unfold threeSiteIndicator; simp [hh]
    have al : 0≤ squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
    obtain ⟨i,hi3,ix'⟩ := Finset.mem_map.mp hh
    have hk3 : D.k i=3 := (Finset.mem_filter.mp hi3).2
    have ix : x=jK (BinaryIRSProfile.domain i) := ix'.symm
    have Mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    let y := C (D.y i)
    let V := ext (planeValue S+planeMap y)
    let P₀ := ext (planeMap (p+q*y))
    let R₀ := ext (planeMap (r+q*y^2))
    have Ve : V=v+ext (planeMap y) := by simp only [V,v,map_add]
    have Pe : P₀=P+Q*ext (planeMap y) := by simp only [P₀,P,Q,map_add,map_mul]
    have Re : R₀=R+Q*(ext (planeMap y))^2 := by simp only [R₀,R,Q,map_add,map_mul,map_pow]
    obtain ⟨e₁,e₂,_⟩ := translated_sums Q P R v (ext (planeMap y))
    have line' : M*J=Q*V+P₀ := by rw [Ve,Pe,e₁]; exact line
    have det' : M^2*k=P₀^2+Q*R₀ := by rw [Pe,Re,e₂]; exact det
    have P2 : P₀=0 ∨ 2≤ ord x P₀ := by
      rw [ix]
      apply extended_order_at_least _ _ 2
      have d := native_shifted_p_order_two51 i hk3 bn p q r p2 q2 r2
      exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
    have R4 : R₀=0 ∨ 4≤ ord x R₀ := by
      rw [ix]
      apply extended_order_at_least _ _ 4
      have d := native_high_shifted_r_order_four_three i hk3 bn p q r p2 q2 r2
      exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
    obtain ⟨_,mix⟩ := shifted_mixture_three41 S p q r qn bn p2 q2 r2 i (by omega) hk3 x ix
    have q := general_polar_mass_high_three51 x Qn Mne kn line' det' Mo Q0 P2 R4 mix
    rw [one]
    omega
  · have none : threeSiteIndicator D x=0 := by unfold threeSiteIndicator; simp [hh]
    rw [none,mul_zero,add_zero]
    exact native_polar_mass_site S p q r bn qn p2 q2 r2 cap x

theorem native_polar_tight_degree51 {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) :
    2*(nativePolarDenDegree S p q:ℤ)+2*(D.n3:ℤ)≤
      spatialDegree (nativeDeterminantValue p q r)+4*((D.n0+D.n1:ℕ):ℤ) := by
  let J := ext (nativePolarQuotient S p q)
  let k := ext (nativeDeterminantValue p q r)
  let A := (ratModel J).denom.roots.toFinset
  let B := (ratModel k).num.roots.toFinset
  let C := (ratModel k).denom.roots.toFinset
  let U := (A∪(B∪C))∪threePolarNodes D
  have row (x : L) (_ : x∈U) : 2*((-ord x J).toNat:ℤ)+2*threeSiteIndicator D x≤ ord x k+4*squarePolarAllowance D x := by
    have h := native_polar_tight_site51 S p q r bn qn p2 q2 r2 cap x
    change 2*max 0 (-ord x J)+2*threeSiteIndicator D x≤ ord x k+4*squarePolarAllowance D x at h
    omega
  have sum := Finset.sum_le_sum row
  have n : (ratModel J).denom.roots.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_left
  have b : (ratModel k).num.roots.toFinset⊆U := Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have c : (ratModel k).denom.roots.toFinset⊆U := Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_threeSiteIndicator_eq D cap U Finset.subset_union_right,←Nat.cast_sum,sum_neg_ord_eq_denom_degree J U n,Finset.sum_add_distrib,
    sum_ord_eq_intDegree k U b c,←Finset.mul_sum] at sum
  have g := sum_allowance_le D U
  rw [←spatialDegree_extend jK _ (native_determinant_nonzero S p q r p2 q2 r2)]
  change 2*((ratModel J).denom.natDegree:ℤ)+2*(D.n3:ℤ)≤(ratModel k).intDegree+4*((D.n0+D.n1:ℕ):ℤ)
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace


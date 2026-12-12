import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeSimpleCount6419
import ProximityPrize.SubmissionBinaryLower.CrossSimpleGap6419
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un


theorem native_alpha_zero_phi_simple6419 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pzero : A.P=0) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let u := spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let l : ℤ := (D.n0+D.n1:ℕ)
    let n₃ : ℤ := D.n3
    (-3*u + 18*pole + 6*((denominator (D.gj 2)).natDegree:ℤ) ≤
      18*k + 4*((D.gj 2).natDegree:ℤ) + 6*spatialDegree B.next + 60*l - 72*n₃ +
      2*((D.W_F:ℤ)-5242874) + 4*((D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card:ℕ):ℤ)) := by
  obtain ⟨F,good,count⟩ := native_exterior_simple_count6419 D
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let a := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let S₁ := support (ext k)∪support (ext u)
  let S₂ := support (ext B.next)∪(support (ext A.P)∪support (ext a))
  let S₃ := (pΦ∪alphaThreeSites D)∪F
  let set := (S₁∪S₂)∪S₃
  have ck : support (ext k)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu : support (ext u)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf : support (ext B.next)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have ca : support (ext a)⊆set := Finset.subset_union_right.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ct : pΦ⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have cc : alphaThreeSites D⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have cF : F⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have ks := sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us := sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu
  have fs := sum_extension B.next B.next_ne set cf
  have ts := sum_neg_ord_eq_denom_degree Φ set ct
  have three := sum_three_credit D cap set cc
  have slots := sum_allowance_le D set
  have point (x : L) := native_alpha_nonzero_phi_places A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
  have row (x : L) (_ : x∈set) :
      -3*ord x (ext u)+18*((-ord x Φ).toNat:ℤ)+(if x∈F then (4:ℤ) else 0)≤
        18*ord x (ext k)+4*ord x (ext a)+6*ord x (ext B.next)+60*squarePolarAllowance D x-
          72*alphaThreeCredit D x := by
    have cv : ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) := by omega
    rw [cv]
    by_cases hx : x∈F
    · rw [ite_eq_left hx]
      obtain ⟨away,simple⟩ := good x hx
      have outside : ¬∃ i : I, x=jK (BinaryIRSProfile.domain i) := by
        rintro ⟨i,h⟩
        exact away i h.symm
      have noFee : squarePolarAllowance D x=0 := by
        apply ite_eq_right
        intro h
        obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
        exact away i e
      have credit := alphaThreeCredit_exterior D x outside
      obtain ⟨e,m,piBound,data,pay,node⟩ := native_alpha_companion_order_rows A B p0 bn qn r p2 q2 r2
        Rn Tn Φn norm width cap primitive x
      obtain ⟨unit6419,un,_,_,Gprop,Yprop,_⟩ := A.cross_zero_proportional B Pzero
      have uN := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
      have u0 : ord x (ext (planeMap (C unit6419)))=0 := extended_constant_order x unit6419
      have Gn : ext (planeMap A.G)≠0 := (_root_.map_ne_zero ext).mpr (nz _
        (fun z => qn ((IsFractionRing.injective K[X] E) (by
          have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
          rw [h,z,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]))))
      have Yn : ext (planeMap A.Y)≠0 := (_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
      have gEq : ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))) := by
        rw [Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
      have yEq : ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
        rw [Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
      have h := data.zero_cross_simple gEq yEq noFee simple
      dsimp only [u,k,a,Φ]
      linarith only [h,credit]
    · rw [ite_eq_right hx,add_zero]
      exact (point x).2 Pzero
  have sum := Finset.sum_le_sum row
  have bonus : (∑ x∈set,if x∈F then (4:ℤ) else 0)=4*(F.card:ℤ) := by
    rw [←Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr cF]
    simp [mul_comm]
  rw [Finset.sum_add_distrib,bonus] at sum
  have asum := sum_extension a (nz _ D.g2_ne_zero) set ca
  have asum' : (∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ) := by
    dsimp only [a] at asum
    rw [spatialDegree_algebraMap] at asum
    exact asum
  rw [Finset.sum_add_distrib,←Finset.mul_sum,us,←Finset.mul_sum,←Nat.cast_sum,ts,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,ks,←Finset.mul_sum,asum',←Finset.mul_sum,fs,←Finset.mul_sum,←Finset.mul_sum,three] at sum
  change -3*spatialDegree u+18*((ratModel Φ).denom.natDegree:ℤ)+_≤_
  linarith only [sum,slots,count]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

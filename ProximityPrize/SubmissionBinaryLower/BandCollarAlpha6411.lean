import ProximityPrize.SubmissionBinaryLower.NativeAlphaCrossZeroInfinity6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant B6407ScaledShearPullback
open B6407ExteriorNative B6407P0Profile
open B6401FactorBound (G_val)
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "Γ" => FractionRing L[X]
local notation "ιK" => (algebraMap K L)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

private theorem poly_nz {F : Type*} [Field F] (p : F[X]) (hn : p≠0) :
    algebraMap F[X] (FractionRing F[X]) p≠0 := fun h => hn
      ((IsFractionRing.injective F[X] (FractionRing F[X])) (h.trans (map_zero _).symm))

private theorem simple_order_one {F : Type*} [Field F] (p : F[X]) (x : F)
    (zero : p.eval x=0) (unit : p.derivative.eval x≠0) : p.rootMultiplicity x=1 := by
  have dn : p.derivative≠0 := fun e => unit (by rw [e,eval_zero])
  have pn : p≠0 := fun e => dn (by rw [e,derivative_zero])
  have sub := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x dn
  rw [rootMultiplicity_eq_zero unit] at sub
  have h := (rootMultiplicity_pos pn).mpr zero
  omega

private theorem odd_source_root (a b m y : L[X]) (v : Γ) (x : L)
    (vn : v≠0) (yn : y≠0) (zero : a.eval x=0) (simple : a.derivative.eval x≠0)
    (bo : b.eval x≠0) (mo : m.eval x≠0)
    (eqn : algebraMap L[X] Γ (a*b)/algebraMap L[X] Γ m=v^2*algebraMap L[X] Γ y) :
    y.eval x=0 := by
  have an : a≠0 := fun e => simple (by rw [e,derivative_zero,eval_zero])
  have bn : b≠0 := fun e => bo (by rw [e,eval_zero])
  have mn : m≠0 := fun e => mo (by rw [e,eval_zero])
  have oo := congrArg (ord x) eqn
  rw [ord_fraction x (mul_ne_zero an bn) mn,rootMultiplicity_mul (mul_ne_zero an bn),
    simple_order_one a x zero simple,rootMultiplicity_eq_zero bo,rootMultiplicity_eq_zero mo,
    ord_mul x (pow_ne_zero 2 vn) (poly_nz y yn),ord_pow x vn,ord_algebraMap] at oo
  by_contra notRoot
  rw [rootMultiplicity_eq_zero notRoot] at oo
  omega

theorem alpha_exterior_denominator {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (middle : D.gj 1≠0)
    (high : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874)) :
    3*((denominator (D.gj 2)).natDegree:ℤ) ≤
      ((D.W_F:ℤ)-5242874)+2*((nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3:ℕ)+
      2*(G_val D.W_F D.k D.Az).toNat+2*((A.Y).natDegree:ℤ) := by
  classical
  obtain ⟨κ,_,_,hg⟩ := hasse_zero_of_high_sites_with_coefficient s (native_hasse_budget_of_profile s high)
  obtain ⟨B,C,sz,_,good,common⟩ := simple_exterior_partition_of_hasse_zero s κ hg
  have cg := exterior_content_card_le C (fun x hx => (common x hx).1) (fun x hx => (common x hx).2)
  have fee := fit_slack_le_signed_gap D
  have exc := native_all_exceptional_count D
  have mn : Ndom≠0 := fun zero => by
    have deg := locator_degree
    rw [zero,natDegree_zero] at deg
    omega
  have o : nativeBetaCoefficient D≠0 := div_ne_zero (poly_nz _ (mul_ne_zero D.g2_ne_zero middle)) (poly_nz _ mn)
  have yn : A.Y≠0 := by
    intro ky
    have u := A.layer.factor
    change nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y at u
    rw [ky,map_zero,mul_zero] at u
    exact o u
  have f := congrArg (extend ιK) A.layer.factor
  change extend ιK (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=
    extend ιK (A.layer.next^2*planeMap A.Y) at f
  simp only [planeMap,map_div₀,map_mul,map_pow,extend_algebraMap] at f
  have ymap : A.Y.map ιK≠0 := (Polynomial.map_ne_zero_iff (ιK).injective).mpr yn
  have all (x : L) (hx : x∈B) : (A.Y.map ιK).eval x=0 := by
    obtain ⟨ax,ad,apart,_,bx,_⟩ := good x hx
    apply odd_source_root ((D.gj 2).map ιK) ((D.gj 1).map ιK) (Ndom.map ιK) _ (extend ιK A.layer.next) x
      ((_root_.map_ne_zero _).mpr A.layer.next_ne) ymap ax ad bx (map_locator_at x apart)
    simpa only [map_mul] using f
  have subset : B⊆(A.Y.map ιK).roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots ymap).mpr (all x hx))
  have bound := (Finset.card_le_card subset).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [natDegree_map_eq_of_injective (ιK).injective] at bound
  have d := D.hWF_lo
  change 5242875≤D.W_F+1 at d
  have small := D.natDegree_gj_le 2
  have red : (denominator (D.gj 2)).natDegree ≤ (D.gj 2).natDegree := by
    obtain ⟨g,gn,_,eq⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have e := congrArg natDegree eq
    rw [natDegree_mul gn (denominator_nonzero_and_relation _ D.g2_ne_zero).1] at e
    omega
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at small
  omega

private theorem impossible_simple_cube (a b m y : L[X]) (v : Γ) (x : L)
    (vn : v≠0) (yn : y≠0) (zero : a.eval x=0) (simple : a.derivative.eval x≠0)
    (bo : b.eval x≠0) (mo : m.eval x≠0) (sep : y.rootMultiplicity x≤1)
    (eqn : algebraMap L[X] Γ (a*b)/algebraMap L[X] Γ m=v^4*(algebraMap L[X] Γ y)^3) : False := by
  have an : a≠0 := fun e => simple (by rw [e,derivative_zero,eval_zero])
  have bn : b≠0 := fun e => bo (by rw [e,eval_zero])
  have mn : m≠0 := fun e => mo (by rw [e,eval_zero])
  have oo := congrArg (ord x) eqn
  rw [ord_fraction x (mul_ne_zero an bn) mn,rootMultiplicity_mul (mul_ne_zero an bn),
    simple_order_one a x zero simple,rootMultiplicity_eq_zero bo,rootMultiplicity_eq_zero mo,
    ord_mul x (pow_ne_zero 4 vn) (pow_ne_zero 3 (poly_nz y yn)),ord_pow x vn,ord_pow x (poly_nz y yn),ord_algebraMap] at oo
  omega


theorem alpha_cross_zero_denominator {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B₂ : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (zero : A.P=0)
    (middle : D.gj 1≠0)
    (high : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874)) :
    3*((denominator (D.gj 2)).natDegree:ℤ) ≤
      ((D.W_F:ℤ)-5242874)+2*((nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3:ℕ)+
      2*(G_val D.W_F D.k D.Az).toNat := by
  classical
  obtain ⟨κ,_,_,hg⟩ := hasse_zero_of_high_sites_with_coefficient s (native_hasse_budget_of_profile s high)
  obtain ⟨B,C,sz,_,good,common⟩ := simple_exterior_partition_of_hasse_zero s κ hg
  have cg := exterior_content_card_le C (fun x hx => (common x hx).1) (fun x hx => (common x hx).2)
  have fee := fit_slack_le_signed_gap D
  have exc := native_all_exceptional_count D
  have mn : Ndom≠0 := fun zero => by
    have deg := locator_degree
    rw [zero,natDegree_zero] at deg
    omega
  have o : nativeBetaCoefficient D≠0 := div_ne_zero (poly_nz _ (mul_ne_zero D.g2_ne_zero middle)) (poly_nz _ mn)
  have yn : A.Y≠0 := by
    intro ky
    have u := A.layer.factor
    change nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y at u
    rw [ky,map_zero,mul_zero] at u
    exact o u
  obtain ⟨c,cn,_,_,_,yc,_⟩ := A.cross_zero_proportional B₂ zero
  let u := B₂.next*(planeMap (Polynomial.C c))^2
  have un : u≠0 := mul_ne_zero B₂.next_ne (pow_ne_zero 2 (poly_nz _ (C_ne_zero.mpr cn)))
  have eqB : A.layer.next=B₂.next^2*planeMap (alphaY (Polynomial.C A.eta) B₂.num B₂.den) := B₂.factor
  have ee : nativeBetaCoefficient D=u^4*(planeMap A.Y)^3 := by
    rw [show nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y from A.layer.factor,eqB,yc]
    simp only [map_mul,map_pow]
    unfold u
    ring
  have f := congrArg (extend ιK) ee
  change extend ιK (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=
    extend ιK (u^4*(planeMap A.Y)^3) at f
  simp only [planeMap,map_div₀,map_mul,map_pow,extend_algebraMap] at f
  have ymap : A.Y.map ιK≠0 := (Polynomial.map_ne_zero_iff (ιK).injective).mpr yn
  have empty : B=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ax,ad,apart,_,bx,_⟩ := good x hx
    apply impossible_simple_cube ((D.gj 2).map ιK) ((D.gj 1).map ιK) (Ndom.map ιK) _ (extend ιK u) x
      ((_root_.map_ne_zero _).mpr un) ymap ax ad bx (map_locator_at x apart)
      (rootMultiplicity_le_one_of_separable ((alphaY_separable A.layer.coprime).map (f:=ιK)) x)
    simpa only [map_mul] using f
  rw [empty,Finset.card_empty,zero_add] at sz
  have d := D.hWF_lo
  change 5242875≤D.W_F+1 at d
  have small := D.natDegree_gj_le 2
  have red : (denominator (D.gj 2)).natDegree ≤ (D.gj 2).natDegree := by
    obtain ⟨g,gn,_,eq⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have e := congrArg natDegree eq
    rw [natDegree_mul gn (denominator_nonzero_and_relation _ D.g2_ne_zero).1] at e
    omega
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at small
  omega

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar

import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
theorem ord51 (x : L) {U V W : G} (un : U≠0) (vn : V≠0) (wn : W≠0)
    (eq : W=U+V) :
    min (ord x U) (ord x V) ≤ ord x W ∧
    (ord x U≠ord x V → ord x W=min (ord x U) (ord x V)) := by
  rw [eq] at wn ⊢
  refine ⟨min_le_ord_add x un vn wn,?_⟩
  intro ne
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    exact (ord_add_of_lt x un vn h).2
  rw [min_eq_right h.le,add_comm]
  exact (ord_add_of_lt x vn un h).2
theorem locator51 (x : L) {M c d y g : G}
    (mn:M≠0) (cn:c≠0) (dn:d≠0) (yn:y≠0) (gn:g≠0)
    (loc:M*d^4=c^4*y+g^4) (c0:ord x c=0) (m0:0≤ord x M)
    (d0:0≤ord x d) (g0:0≤ord x g) (src:ord x y=0∨ord x y=1) :
    (0<ord x g → ord x d=0 ∧ ord x y=ord x M) ∧
    (0<ord x d → ord x y=0) := by
  have h:=(ord51 x (mul_ne_zero (pow_ne_zero _ cn) yn) (pow_ne_zero 4 gn)
    (mul_ne_zero mn (pow_ne_zero 4 dn)) loc).2
  rw [ord_mul x (pow_ne_zero _ cn) yn,ord_mul x mn (pow_ne_zero _ dn),
    ord_pow x cn,ord_pow x dn,ord_pow x gn] at h
  constructor
  · intro gp
    have he:=h (by omega)
    omega
  intro dp
  by_contra hn
  have he:=h (by omega)
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

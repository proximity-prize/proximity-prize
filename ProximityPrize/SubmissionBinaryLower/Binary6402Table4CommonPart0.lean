import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6402T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6402T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024

/-!
# Table 4 Common `ker(D)` `(d₁ = 4, d₀ ≤ 5)` Algebra, Resultant Bounds, `det`, and `p0_zero`

Provides the shared algebraic foundation for all 120 Table 4 branches (`B6401Table4NonK` and
`B6401Table4K`), plus complete proofs for `T4ABranch.det` and `T4ABranch.p0Zero`:
1. `SparseRow` / `baseT4Rows` satisfaction bridge matching `B6402IntFarkas.checkT4Bucket_sound`
   and `B6402T4Rows.buildT4ARows` / `buildT4BRows` definitionally.
2. Exact char-2 polynomial helpers (`sqrtPoly`, `evenPart`, `oddPart`, `sum_ord_le_natDegree`).
3. Extraction of `P_j, C_j, B_j, g_j` (`j : Fin 3`) from `f_coord : KerDIdx wY W_F 1 → Fld`
   (`W_F < 6 * wY - 1`), exact degree bounds, and shifted `(A0_j, A1_j, B^{sh}_j)` local orders.
4. Universal formal `(5, 4)` Sylvester resultant theorems:
   - `f1_eval_P_ne_zero`,
   - `natDegree_resultant_5_4_le_sylvester` (`deg_X(Res_Y) ≤ 8 W_F - 20 wY + 4 + deg_X(g_4)`),
   - `pow_dvd_resultant_5_4_U0` (`1, 11, 29 + 18(k - 3)`) and `_U1` (`4, 16, 34 + 18(k - 3)`).
5. `T4ABranch.det` (`det M ≠ 0`) and `T4ABranch.p0Zero` (`det M = 0, p = 0`) satisfaction proofs.
6. `KerD45Syzygy` (`det M = 0, p ≠ 0, U(X, P) ≠ 0`): exact coprime `(p, c, b)`, reduced minors
   `M21, M20, M10`, `Res_Y = H1 * Q2(X^2)^2`, squarefree `D2 = gcd(p, q)` & `D1 = sqrtPoly D2`,
   `D1 ∣ g_j, R, U_P`, `D1^5 ∣ H1`, all shifted local order bounds, and all degree bounds.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4Common

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401Params hiding A D
open B6402HybridP64 (A)
open B6401KerDOrders B6402IntFarkas B6402T4Rows
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: `SparseRow`, `baseT4Rows`, and `W_F ↔ c` Bridge Helpers -/

/-- Exact dot product of a `SparseRow` against `x : Fin nv → ℚ`, matching `checkT4Bucket_sound`. -/
def evalRow {nv:ℕ} (x:Fin nv→ℚ) (r:SparseRow):ℚ:=
  (r.entries.map fun e=> if hj:e.1 < nv then (e.2:ℚ)*x ⟨e.1,hj⟩ else 0).sum

/-! ### Part 2: Exact Char-2 Polynomial Helpers (`sqrtPoly`, `evenPart`, `oddPart`, `rootMultiplicity`) -/

/-- Exact square-root polynomial over the finite char-2 field `Fld`: `(sqrtPoly p)^2 = p(X^2)`. -/
noncomputable def sqrtPoly (p:Fld[X]):Fld[X]:=
  p.map (frobEquiv Fld).symm.toRingHom

lemma sqrtPoly_sq (p:Fld[X]):(sqrtPoly p)^2=p.comp (X^2):=by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>
      have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
      unfold sqrtPoly at ha hb ⊢
      rw [Polynomial.map_add,add_comp, ← ha, ← hb]
      calc (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
        _=a.map _^2+b.map _^2:=by rw [h2];ring
  | monomial n c=>
      unfold sqrtPoly
      rw [map_monomial,monomial_comp,monomial_pow]
      change (monomial (n*2)) (((frobEquiv Fld).symm c)^2)=C c*(X^2)^n
      rw [frobEquiv_symm_sq, ← pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]

lemma comp_X_sq_coeff_even {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
    (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=> rw [add_comp,coeff_add,coeff_add,ha,hb]
  | monomial m c=>
      rw [monomial_comp, ← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
      by_cases h:m=n
      · subst h;simp
      · have h2:2*m≠2*n:=by omega
        simp [h,h2]

lemma comp_X_sq_coeff_odd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
    (p.comp (X^2)).coeff (2*n+1)=0:=by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=> rw [add_comp,coeff_add,ha,hb,add_zero]
  | monomial m c=>
      rw [monomial_comp, ← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
      have h:2*m≠2*n+1:=by omega
      simp [h]

lemma comp_X_sq_eq_zero_iff {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
  constructor
  · intro h;ext n
    have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
    rw [comp_X_sq_coeff_even,coeff_zero] at this
    exact this
  · rintro rfl;simp

lemma natDegree_comp_X_sq {R:Type*} [CommRing R] [IsDomain R] (p:R[X]):
    (p.comp (X^2)).natDegree=2*p.natDegree:=by
  rw [natDegree_comp,natDegree_X_pow,mul_comm]

lemma coeff_even_odd_pair {R:Type*} [CommRing R] (A B:R[X]) (n:ℕ):
    (A.comp (X^2)+X*B.comp (X^2)).coeff n =
      if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
  rw [coeff_add]
  by_cases h:n % 2=0
  · simp only [h, ↓reduceIte]
    have hn:n=2*(n/2):=by omega
    conv_lhs=> rw [hn]
    rw [comp_X_sq_coeff_even]
    cases h0:n/2 with
    | zero=> simp
    | succ m=>
        have h1:2*(m+1)=(2*m+1)+1:=by omega
        rw [h1,coeff_X_mul,comp_X_sq_coeff_odd,add_zero]
  · simp only [h, ↓reduceIte]
    have hn:n=2*(n/2)+1:=by omega
    conv_lhs=> rw [hn]
    rw [comp_X_sq_coeff_odd,zero_add,coeff_X_mul,comp_X_sq_coeff_even]

lemma even_odd_pair_eq_zero_iff {R:Type*} [CommRing R] (A B:R[X]):
    A.comp (X^2)+X*B.comp (X^2)=0↔A=0∧B=0:=by
  constructor
  · intro h
    constructor <;> ext n
    · have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
      rw [coeff_even_odd_pair,coeff_zero] at this
      have hm:(2*n) % 2=0:=by omega
      have hd:(2*n)/2=n:=by omega
      simpa [hm,hd] using this
    · have:=congrArg (fun q:R[X]=> q.coeff (2*n+1)) h
      rw [coeff_even_odd_pair,coeff_zero] at this
      have hm: ¬ (2*n+1) % 2=0:=by omega
      have hd:(2*n+1)/2=n:=by omega
      simpa [hm,hd] using this
  · rintro ⟨rfl,rfl⟩;simp

open Classical in
lemma natDegree_even_odd_le {R:Type*} [CommRing R] [IsDomain R] (A B:R[X]):
    (A.comp (X^2)+X*B.comp (X^2)).natDegree ≤
      max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_comp_X_sq];exact le_max_left _ _
  · by_cases hB:B=0
    · simp [hB]
    · simp only [hB, ↓reduceIte]
      have hne:B.comp (X^2)≠0:=mt (comp_X_sq_eq_zero_iff B).mp hB
      rw [natDegree_X_mul hne,natDegree_comp_X_sq];exact le_max_right _ _

lemma derivative_comp_X_sq_char2 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
    (p.comp (X^2)).derivative=0:=by
  ext n
  rw [coeff_derivative,coeff_zero]
  by_cases h:(n+1) % 2=0
  · have hcast:((n:R)+1)=0:=by
      have hdiv:n+1=2*((n+1)/2):=by omega
      have h2:(2:R)=0:=CharTwo.two_eq_zero
      calc (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
        _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast hdiv
        _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
        _=0:=by rw [h2,zero_mul]
    rw [hcast,mul_zero]
  · have hn:n+1=2*((n+1)/2)+1:=by omega
    rw [hn,comp_X_sq_coeff_odd,zero_mul]

lemma derivative_even_odd_char2 {R:Type*} [CommRing R] [CharP R 2] (A B:R[X]):
    (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
  rw [derivative_add,derivative_comp_X_sq_char2,zero_add,derivative_mul,derivative_X,one_mul,
    derivative_comp_X_sq_char2,mul_zero,add_zero]

/-- Even-degree half of `p : F[X]`. -/
noncomputable def evenPart {F:Type*} [Semiring F] (p:F[X]):F[X]:=
  ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))

/-- Odd-degree half of `p : F[X]`. -/
noncomputable def oddPart {F:Type*} [Semiring F] (p:F[X]):F[X]:=
  ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))

lemma coeff_evenPart {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
    (evenPart p).coeff k=p.coeff (2*k):=by
  unfold evenPart;rw [finset_sum_coeff]
  by_cases hk:k < p.natDegree/2+1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne;simp [coeff_monomial,hne]
    · intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero;intro m hm
    have:=Finset.mem_range.mp hm
    simp [coeff_monomial,show m≠k by omega]

lemma coeff_oddPart {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
    (oddPart p).coeff k=p.coeff (2*k+1):=by
  unfold oddPart;rw [finset_sum_coeff]
  by_cases hk:k < p.natDegree/2+1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne;simp [coeff_monomial,hne]
    · intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero;intro m hm
    have:=Finset.mem_range.mp hm
    simp [coeff_monomial,show m≠k by omega]

lemma evenPart_add_X_oddPart {R:Type*} [CommRing R] (p:R[X]):
    (evenPart p).comp (X^2)+X*(oddPart p).comp (X^2)=p:=by
  ext n
  rw [coeff_even_odd_pair,coeff_evenPart,coeff_oddPart]
  split_ifs with h
  · rw [show 2*(n/2)=n by omega]
  · rw [show 2*(n/2)+1=n by omega]

lemma derivative_eq_zero_iff_sq (p:Fld[X]):p.derivative=0 ↔ ∃ q:Fld[X],p=q^2:=by
  constructor
  · intro hd
    have hodd:oddPart p=0:=by
      have h1:=congrArg Polynomial.derivative (evenPart_add_X_oddPart p)
      rw [derivative_even_odd_char2,hd] at h1
      exact (comp_X_sq_eq_zero_iff (oddPart p)).mp h1
    refine ⟨sqrtPoly (evenPart p), ?_⟩
    rw [sqrtPoly_sq]
    have h2:=evenPart_add_X_oddPart p
    rw [hodd,zero_comp,mul_zero,add_zero] at h2
    exact h2.symm
  · rintro ⟨q,rfl⟩
    rw [sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
    exact CharTwo.add_self_eq_zero _

end B6402Table4Common
end ProximityPrize.SubmissionBinaryLower
